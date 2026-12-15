"""Validate the run recurrence against raw 4/6-cycle graphs and local edges."""
from component_count import component_count
from reachability import Strip
from verify_reachability import components, local_masks, patterns
from verify_short_flips import analyze


def check_boards():
    tests = [(w, d, marks) for w in (2, 4, 6, 8) for d in range(1-w, w, 2)
             for marks in patterns(w-abs(d))]
    tests.append((10, -1, (1, 4, 7)))
    total = groups = 0
    for w, d, marks in tests:
        n, parts = analyze(w, marks, d)
        e = d + (1 if (w+d) % 4 == 1 else -1)
        strip = Strip(w-abs(e), int(abs(e) > abs(d)), marks)
        assert component_count(strip) == len(parts), (w, d, marks)
        total += n
        groups += len(parts)
    print(f'Whole boards: {len(tests)} prescriptions, {total:,} instances, {groups} groups.')


def check_local():
    cases = states = groups = 0
    signatures = {}
    for r in range(1, 7):
        for longer, sign in ((True, -1), (True, 1), (False, -1)):
            size = 2*r if longer else 2*r-2
            if not size:
                continue
            for marks in patterns(2*r-1):
                strip = Strip(size, int(not longer), marks)
                masks = local_masks(r, longer, marks, sign)
                count = sum(1 for _ in components(masks))
                assert component_count(strip) == count, (size, longer, sign, marks)
                lengths = [1]
                for a, b in zip(marks, marks[1:]):
                    if b == a+1:
                        lengths[-1] += 1
                    else:
                        lengths.append(1)
                signature = (longer, marks[0] == 1, marks[-1] == 2*r-1, tuple(lengths))
                assert signatures.setdefault(signature, count) == count
                if len(marks) >= 3 and max(lengths) == 1:
                    ends = 0 if longer else (marks[0] != 1) + (marks[-1] != 2*r-1)
                    assert count == (len(marks)+2+2*ends) * 2**(len(marks)-3)
                cases += 1
                states += len(masks)
                groups += count
    print(f'Local strips: {cases} cases, {states:,} states, {groups:,} groups, '
          f'{len(signatures)} distinct run and boundary patterns.')


def check_examples():
    for middle, expected in ((4, [1, 3, 5, 5, 6]), (6, [2, 2, 5, 5, 6])):
        masks = local_masks(6, False, (1, middle, 11), -1)
        assert sorted(map(len, components(masks))) == expected
    # Both cases have two runs of lengths 1 and 2. Touching the right end matters.
    assert component_count(Strip(6, 1, (1, 4, 5))) == 3
    assert component_count(Strip(6, 1, (1, 6, 7))) == 2
    # Closed form, well beyond enumeration. At 303 isolated marks there are
    # 2^302 possible vectors of run parities, with both ends touched here.
    assert component_count(Strip(906, 1, range(1, 908, 3))) == 305 * 2**300


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    check_examples()
    check_boards()
    check_local()
