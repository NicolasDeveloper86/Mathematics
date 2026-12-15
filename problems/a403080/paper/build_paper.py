"""Rebuild the paper with Python 3.10+, ReportLab 4 and Cambria/Calibri.

Use PAPER_FONTS to select the directory holding the Microsoft fonts.
The board diagrams are drawn from the checked matching coordinates.
"""
import os
import sys
import re
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from flip_boards import Problem
from component_size import component_size
from component_count import component_count

fonts = Path(os.getenv('PAPER_FONTS', 'C:/Windows/Fonts'))
for name, file in [('Book','cambria.ttc'), ('Bold','cambriab.ttf'), ('It','cambriai.ttf'),
                   ('Heavy','cambriaz.ttf'), ('UI','calibri.ttf'), ('UIB','calibrib.ttf')]:
    fm.registerFont(TTFont(name, str(fonts/file)))
fm.registerFontFamily('Book',normal='Book',bold='Bold',italic='It',boldItalic='Heavy')
fm.registerFontFamily('UI',normal='UI',bold='UIB',italic='UI',boldItalic='UIB')
out = ROOT/'Matching-components.pdf'
W,H=A4
M=54
B=W-2*M
INK='#152C40'
SEA='#03685F'
GREY='#486078'
LIGHT='#D4DFE4'
GOLD='#AE5026'
c=Canvas(str(out),pagesize=A4,invariant=1)
c.setTitle('Prescribed marks and short flips on the triangular grid')
c.setAuthor('NicolasDeveloper86 / Mathematics project')
c.setSubject('Perfect matching enumeration, flip connectivity and component sizes')

def line(x,y,u,v,col=LIGHT,lw=.65):
    c.setStrokeColor(HexColor(col)); c.setLineWidth(lw)
    c.line(x,H-y,u,H-v)

def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col)); c.rect(x,H-y-h,w,h,fill=1,stroke=0)

def txt(x,y,t,size=10,font='UI',col=INK,align='left'):
    c.setFillColor(HexColor(col)); c.setFont(font,size)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,H-y,t)

def inline(t):
    t=re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',t)
    t=re.sub(r'_(\{[^}]+\}|[a-zA-Z0-9])',lambda m:'<sub>'+m[1].strip('{}')+'</sub>',t)
    t=re.sub(r'\^(\{[^}]+\}|[a-zA-Z0-9])',lambda m:'<super>'+m[1].strip('{}')+'</super>',t)
    return t.replace(' & ',' &amp; ')

def para(t,y,size=11.2,ratio=1.32,x=M,width=B,font='Book',col=INK,center=False,paint=True):
    p=Paragraph(inline(t),ParagraphStyle('p',fontName=font,fontSize=size,leading=size*ratio,
           textColor=HexColor(col),alignment=1 if center else 0,splitLongWords=0))
    _,h=p.wrap(width,900)
    if paint:p.drawOn(c,x,H-y-h)
    return y+h

def state(w,marks,b,y):
    prob=Problem(w,-1,marks)
    a=prob.build((tuple(map(int,b)),y),{d:(1,2) for d in prob.ordinary})
    assert prob.extract(a)[0]==(tuple(map(int,b)),y)
    return prob,a

def board(x,y,w,marks,b,z,width):
    prob,edges=state(w,marks,b,z)
    d=width/(w-1)
    line(x,y+d,x+width-d,y+width,'#DBEDEB',7)
    for i,j,a,k in edges:
        col=SEA if j-i==k-a else INK
        line(x+j*d,y+i*d,x+k*d,y+a*d,col,2)
    for i in range(w):
        for j in range(w):
            hit=i==j+1 and i in marks
            c.setFillColor(HexColor(GOLD if hit else INK))
            c.circle(x+j*d,H-y-i*d,3.5 if hit else 2,stroke=0,fill=1)
    return prob,edges

def diagram(kind,y,paint):
    if kind=='pair':
        if paint:
            for x,marks,route,z,size,count in [(M+17,(1,2,3),'001',1,64,1),(W/2+16,(1,2,5),'001',1,36,2)]:
                prob,edges=board(x,y+10,6,marks,route,z,99)
                assert component_count(prob.strip)==count and component_size(prob,edges)==size
                txt(x+117,y+26,', '.join(map(str,marks)),15,'Bold',GOLD)
                txt(x+117,y+49,'64 matchings',10,'UI',GREY)
                txt(x+117,y+68,'One group' if count==1 else 'Two groups',11,'UIB',INK)
                txt(x+117,y+88,'64' if count==1 else '28 + 36',13,'Book',SEA)
            line(W/2,y+3,W/2,y+115)
        return y+122
    if kind=='path':
        if paint:
            route=[('010',1),('001',1),('001',3),('010',4)]
            prev=None
            for j,(r,z) in enumerate(route):
                x=M+17+j*125
                _,edges=board(x,y+9,6,(1,2,3),r,z,79)
                if prev is not None:
                    assert len(prev^edges)==6
                    txt(x-23,y+54,'→',16,'Book',SEA,'center')
                txt(x+39,y+110,r+'   /   '+str(z),11,'UIB',INK,'center')
                prev=edges
        return y+119
    if kind=='bars':
        if paint:
            colors=[GOLD,'#D79557','#2F8581','#176365',INK]
            for j,(mid,sizes) in enumerate([(4,[1,3,5,5,6]),(6,[2,2,5,5,6])]):
                p,a=state(12,(1,mid,11),'111',2)
                assert component_size(p,a)==sizes[0]*17280 and component_count(p.strip)==5
                x=M+76
                top=y+6+j*37
                txt(M,top+17,'1, '+str(mid)+', 11',11,'UIB')
                for k,v in enumerate(sizes):
                    dw=(B-76)*v/20
                    rect(x,top,dw-1.2,25,colors[k])
                    txt(x+dw/2,top+17,str(v),11,'UIB',INK if k==1 else '#FFFFFF','center')
                    x+=dw
        return y+82
    raise ValueError(kind)

def typeset(lines,y,size,ratio,pad,paint):
    for t in lines:
        if t.startswith('## '):
            if paint: txt(M,y+15,t[3:],14.3,'Bold',SEA)
            y+=21+pad*.38
        elif t.startswith('= '):
            y=para(t[2:],y+3,size+1,1.36,font='Book',col=SEA,center=True,paint=paint)+pad+3
        elif t.startswith('> '):
            end=para(t[2:],y+7,size,ratio,x=M+13,width=B-19,paint=paint)
            if paint: line(M+1,y+4,M+1,end+3,SEA,2.3)
            y=end+pad+9
        elif t.startswith('@'):
            y=diagram(t[1:],y,paint)+pad*.7
        elif t.startswith('~ '):
            y=para(t[2:],y,9.6,1.19,font='UI',col=GREY,paint=paint)+pad
        elif t.startswith('% '):
            ident,title,url=t[2:].split('|')
            if paint:txt(M,y+10,ident,10,'UIB',SEA)
            start=y
            y=para(title,y,size-0.6,1.19,x=M+29,width=B-40,paint=paint)+pad
            if paint:
                c.linkURL(url,(M,H-y,W-M,H-start),relative=0,thickness=0)
                txt(W-M,y-pad-2,'↗',10,'Book',SEA,'right')
        else:
            y=para(t,y,size,ratio,paint=paint)+pad
    return y-pad

def page(number,src):
    data=[s.strip() for s in src.strip().splitlines() if s.strip()]
    label,title=data.pop(0).split('|')
    c.bookmarkPage(str(number)); c.addOutlineEntry(title,str(number))
    txt(M,37,'MATHEMATICS     /     '+label.upper(),9,'UIB',SEA)
    txt(W-M,37,'A403080      •      15 DEC 2026',9,'UIB',GREY,'right')
    line(M,47,W-M,47)
    if number==1:
        txt(M,92,'Prescribed marks and short flips',27,'Bold')
        txt(M,124,'on the triangular grid',27,'Bold')
        txt(M,153,'NicolasDeveloper86    /    Mathematics project     •     Prepared with OpenAI Codex',10.8,'UIB',GREY)
        y=179
    else:
        txt(M,86,title,22,'Bold')
        assert fm.stringWidth(title,'Bold',22)<B,title
        y=108
    sizes=[(11.7,1.37,11),(11.6,1.33,10),(11.5,1.30,9),(11.4,1.28,8),(11.3,1.26,7),
           (11.1,1.25,6.8),(11,1.24,6.5),(10.8,1.24,6.5),(10.6,1.23,6.4),(10.4,1.22,6.2)]
    for args in sizes:
        if typeset(data,y,*args,False)<H-67: break
    end=typeset(data,y,*args,True)
    print(number,args[0],round(H-end))
    assert end < H-59, (title,end)
    line(M,H-47,W-M,H-47)
    txt(M,H-30,'PRESCRIBED MARKS AND SHORT FLIPS     /     RESEARCH DRAFT',8.6,'UIB',GREY)
    txt(W-M,H-30,str(number).zfill(2),10.5,'UIB',SEA,'right')
    c.showPage()

for number,body in enumerate((ROOT/'paper.txt').read_text(encoding='utf-8-sig').split('\n---\n'),1):
    page(number,body)
c.save()
