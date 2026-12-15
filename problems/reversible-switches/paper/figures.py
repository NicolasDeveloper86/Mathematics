"""Draw the vector figures for the paper with Python 3 and ReportLab 4.
Run before compiling switches.tex if the included figures need rebuilding.
"""
from pathlib import Path
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parent / "figures"
ROOT.mkdir(exist_ok=True)
for name, file in (("regular", "Vera.ttf"), ("bold", "VeraBd.ttf"),
                   ("it", "VeraIt.ttf")):
    pdfmetrics.registerFont(TTFont(name, str(Path(reportlab.__file__).parent / "fonts" / file)))
W = 450
ink, teal, rust = "#142D42", "#006958", "#9A451E"
muted, pale, rule = "#476074", "#EDF5F2", "#BBCECF"


def begin(name, h, title):
    global c, H
    H = h
    c = Canvas(str(ROOT / (name + ".pdf")), pagesize=(W, H), invariant=1,
               pageCompression=1)
    c.setTitle(title)
    c.setAuthor("Nicolas Mendez")
    c.setLineCap(1)


def text(x, y, value, color=ink, size=9, font="regular", align="center"):
    c.setFillColor(HexColor(color))
    c.setFont(font, size)
    method = {"center": c.drawCentredString, "left": c.drawString,
              "right": c.drawRightString}[align]
    method(x, H-y, value)


def line(x, y, u, v, color=rule, lw=.6):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(lw)
    c.line(x, H-y, u, H-v)


def node(x, y, name, color=ink, radius=10, fill="#ffffff", size=10):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(1.1)
    c.setFillColor(HexColor(fill))
    c.circle(x, H-y, radius, stroke=1, fill=1)
    text(x, y+size*.34, name, color, size, "bold")


def paths():
    begin("paths", 134, "All eight states of the three-switch path")
    for x, name in [(3, "Mobile sites"), (112, "Legal moves"), (447, "Record")]:
        text(x, 10, name, muted, 8.7, "bold", "right" if x == 447 else "left")
    line(3, 17, 447, 17)
    rows = [("A", ["000", "100"], "*00"),
            ("C", ["010", "011"], "01*"),
            ("A, B, C", ["001", "101", "111", "110"], "***")]
    for j, (name, states, record) in enumerate(rows):
        y = 37+38*j
        text(3, y+3.2, name, ink, 9.6, "bold", "left")
        text(442, y+3.2, record, teal, 11, "bold", "right")
        if j < 2:
            line(3, y+19, 447, y+19, "#D9E2E5", .45)
        for i, value in enumerate(states):
            x = 132+79*i
            if i:
                prev = states[i-1]
                changed, = [k for k in range(3) if value[k] != prev[k]]
                line(x-59, y, x-20, y, teal, 1.2)
                text(x-39.5, y-3.7, "ABC"[changed], teal, 8.5, "bold")
            c.setFillColor(HexColor(pale))
            c.roundRect(x-20, H-y-10.5, 40, 21, 3, fill=1, stroke=0)
            text(x, y+3.6, value, ink, 10.2, "bold")
    c.save()


def branches():
    begin("branches", 132, "The two sides of a recursive update")
    for j, (heading, desc) in enumerate([
        ("1   Serve one branch", "Set w to help the upper branch."),
        ("2   Return to the junction", "Its new values preserve permission at w.")]):
        dx = j*227
        text(dx+5, 10, heading, ink, 9.35, "bold", "left")
        xy = [(18, 76), (58, 76), (105, 76), (145, 40), (195, 40),
              (145, 101), (195, 101)]
        for a,b in [(0,1),(1,2),(2,3),(3,4),(2,5),(5,6)]:
            x,y = xy[a]
            u,v = xy[b]
            line(dx+x, y, dx+u, v, teal if (a,b) in [(2,3),(3,4)] else "#91A7B0", 1.3)
        for k, (x,y) in enumerate(xy):
            color = rust if k == 2 else (teal if k in (3,4) else muted)
            node(dx+x, y, ["r","","w","v","","",""][k], color,
                 10 if k in (0,2,3) else 5, pale if k in (3,4) else "#FFFFFF", 9)
        text(dx+44, 55, "root side", muted, 8)
        text(dx+170, 25, "away from r", teal, 8)
        x,y=(dx+130,53) if j == 0 else (dx+120,62)
        sign=1 if j == 0 else -1
        line(x, y, x-sign*6, y+sign*1, teal, 1.7)
        line(x, y, x-sign*1.5, y+sign*6, teal, 1.7)
        text(dx+5, 128, desc, muted, 8.6, "regular", "left")
    line(222, 1, 222, 131)
    c.save()


def star():
    begin("star", 146, "An optimal eleven-update route on a star")
    for i, (x,y) in enumerate([(19, 104), (65, 24), (111, 104)]):
        line(65, 75, x, y, muted, 1.25)
        node(x, y, str(i+1), teal, 11, pale)
    node(65, 75, "z", rust, 12)
    text(65, 137, "Three leaves", muted, 8.7, "bold")
    line(142, 3, 142, 143)
    text(159, 12, "Center", rust, 8.4, "bold", "left")
    text(231, 12, "Leaf values", teal, 8.4, "bold", "left")
    text(446, 12, "Moves so far", muted, 8.4, "bold", "right")
    leaves = list("XXX")
    for j,k in enumerate([0, 1, 2, 3, 2, 1, 0]):
        y = 29+j*18
        line(159, y-11, 446, y-11, "#D7E1E3", .5)
        text(174, y+1, str(k), rust, 9.5, "bold")
        if k:
            leaves[k-1] = "H" if j < 3 else "Y"
        for i, label in enumerate(leaves):
            text(241+23*i, y+1, label, teal if i == k-1 else ink, 9.4,
                 "bold" if i == k-1 else "regular")
        if j in (0,3,6):
            text(316, y+1, {0:"start",3:"cross",6:"finish"}[j], muted, 8.2, "it", "left")
        text(421, y+1, str(min(11,j*2)), ink, 9.4, "bold")
    assert leaves == list("YYY")
    c.save()


def square():
    begin("square", 126, "Two components with every coordinate mobile")
    layers = [(0,0),(1,0),(2,0),(3,-1),(3,1),(4,0),(5,0),(6,0)]
    rows = [["0100","0000","1000","1100","1001","1101","1111","1110"],
            ["0001","0101","0111","0011","0110","0010","1010","1011"]]
    for j, row in enumerate(rows):
        color = teal if j == 0 else rust
        pts = [(22+i*67.5,32+62*j+15*h) for i,h in layers]
        for i, value in enumerate(row):
            a,b,d3,d4 = map(int, value)
            tests = [not (b or d4), not (a and d3), b and d4, a or d3]
            for bit, enabled in enumerate(tests):
                if enabled:
                    target = value[:bit] + str(1-int(value[bit])) + value[bit+1:]
                    k = row.index(target)
                    if k < i:
                        line(*pts[i], *pts[k], color, 1.15)
        for (x,y), value in zip(pts, row):
            c.setFillColor(HexColor("#FFFFFF"))
            c.setStrokeColor(HexColor(color))
            c.setLineWidth(.9)
            c.roundRect(x-19, H-y-9.5, 38, 19, 3, fill=1, stroke=1)
            text(x,y+3.1,value,ink,9.2,"bold")
    line(3,63,447,63)
    c.save()


if __name__ == "__main__":
    paths()
    branches()
    star()
    square()
