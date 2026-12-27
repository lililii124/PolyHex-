"""Four rational tests for the single-cap criterion, with no global mesh."""
from fractions import Fraction as Q
import json
import six


def layer(points, z):
    return tuple((Q(x), Q(y), Q(z)) for x, y in points)


def examples():
    square = [(0, 0), (1, 0), (1, 1), (0, 1)]
    B, C = layer(square, 0), layer(square, 1)
    yield "skew-inset", B, C, layer(
        [("2/11", "3/22"), ("2/3", "1/6"), ("2/3", "2/3"), ("2/11", "8/11")], 1
    ), None
    yield "product", B, C, layer(
        [("1/4", "1/4"), ("3/4", "1/4"), ("3/4", "3/4"), ("1/4", "2/3")], 1
    ), "inconsistent product"
    yield "affinity", B, C, layer(
        [("1/4", "1/4"), ("3/4", "1/4"), ("3/4", "3/4"), ("3/8", "5/8")], 1
    ), "reciprocals"
    C = layer([(0, -1), (1, "-1/2"), ("2/3", "-1/3"), (0, "-1/4")], 1)
    B = layer([(0, -1), (1, "-1/2"), ("29/30", "-29/60"), (0, "-87/240")], 0)
    K = layer([("5/18", "-5/9"), ("36/49", "-20/49"), ("12/17", "-20/51"), ("5/32", "-5/16")], 1)
    yield "reversal", B, C, K, "some intermediate edge"


def run():
    result = {}
    for name, b, c, k, expected in examples():
        # All five cap tiles have strict turns oriented with the outer cap.
        for face in [k] + [(c[i - 1], c[i], k[i], k[i - 1]) for i in range(4)]:
            for j in range(4):
                a, d, e = [face[t] for t in (j - 2, j - 1, j)]
                six.check((d[0] - a[0]) * (e[1] - a[1]) > (d[1] - a[1]) * (e[0] - a[0]))
        cert = {}
        try:
            cells = six.solve(b + c, c, k, cert)
        except six.NoSix as error:
            six.check(expected and str(error).startswith(expected))
            cert.update(status="excluded", reason=str(error))
        else:
            six.check(expected is None and len(cells) == 6)
            cert.update(status="six")
        result[name] = cert
    six.check(result["product"]["product"] == Q(3, 4))
    six.check(result["reversal"]["beta0"][1] == Q(-47, 160))
    return result


if __name__ == "__main__":
    print(json.dumps(run(), default=str, indent=2))
