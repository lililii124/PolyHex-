"""End prisms and chamber pairs with a shared pole."""
from prism import Block, need, orient, window, stationary, paired, middle, fixed, mixed, comb, ONE


class Prism10(Block):
    """Extrude the matched triangular patches in the prism product chart."""

    def __init__(self, base, dx, cy, belt):
        super().__init__("prism", [base] + dx + cy + belt)
        self.count = 10
        self.caps = list(zip(dx, cy))
        need(len(dx) == len(cy) == 5, "expected five faces per half")

    def materialize(self, index=None):
        if index is None:
            return [self.materialize(i) for i in range(self.count)]
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        j, k = divmod(index, 2)
        left, right = self.caps[j]
        h = tuple(v[k] for v in (*left, *right))
        det = orient(h[0], h[1], h[3], h[4])
        need(det != 0, "degenerate prism")
        return h if det > 0 else tuple(h[i] for i in (0, 3, 2, 1, 4, 7, 6, 5))


class Weld:
    """Two convex reflection chambers meet at a common pole facet."""

    def __init__(self, kind, first, second, pole):
        self.kind = kind
        self.first = Block(kind, first, pole)
        self.second = Block(kind, second, pole)
        self.count = self.first.count + self.second.count

    def materialize(self, index=None):
        if index is None:
            return self.first.materialize() + self.second.materialize()
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        if index < self.first.count:
            return self.first.materialize(index)
        return self.second.materialize(index - self.first.count)

    def boundary(self):
        return self.first.boundary() + self.second.boundary()


def short_end(face, o, initial, options, adjust=False):
    a, b, c, d = face
    x, y, wb, wc, wd, wx, wy = window(face, o)
    _, _, b0, c0, d0, _, _ = initial
    ka, kc, h0, h1, h2, small = options
    A, B, O = map(stationary, (a, b, o))
    C, D = paired(c, y, wy / wc), paired(d, x, wx / wd)
    mc, md = middle(C), middle(D)
    dx = fixed(A, D, ONE, wd)
    cy = fixed(B, C, wb, wc)
    dxo = fixed(O, D, ONE, wd)
    cyo = mixed(mc, O, C, ONE, ONE, kc * wc / c0, True)
    belt = [(D, C, mc, md)]
    yield Prism10((A, B, C, D), dx, cy, belt)
    top = belt + mixed(D, O, C, h1 * wd / d0, ONE, kc * wc / c0, small[1])
    left = dx + mixed(D, O, A, h0 * wd / d0, ONE, ka, small[0])
    right = cy + mixed(B, O, C, h2 * wb / b0, ONE, kc * wc / c0, small[2])
    if adjust:
        yield Weld("weldR", top + dxo, right, comb((O, C, mc), (ONE, ONE, ONE)))
        yield Block("left", left + dxo)
    else:
        yield Weld("weldL", top + cyo, left, comb((O, D, md), (ONE, ONE, ONE)))
        yield Block("right", right + cyo)
