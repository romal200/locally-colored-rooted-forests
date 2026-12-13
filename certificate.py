"""Exact cross-checks for the uniform estimates in the proof.

Run from the source directory with Python 3. All comparisons are rational.
Decimal formatting is used only for the printed report. The Lean proof is
self-contained and does not read this file or any of its output.
"""
from fractions import Fraction as Q
from math import factorial

from finite import counts


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def show(name, value, bound, upper=True):
    ok = value <= bound if upper else value >= bound
    require(ok, name)
    print(f"PASS {name:32s} {float(value):.12g} {'<=' if upper else '>='} {float(bound):.12g}")


def exp_bounds(x, degree=18):
    """After the next term the ratios never exceed x/(degree+2)."""
    require(Q(0) <= x < degree + 2, "exponential interval")
    low = sum(x**j / factorial(j) for j in range(degree + 1))
    first = x**(degree + 1) / factorial(degree + 1)
    return low, low + first / (1 - x / (degree + 2))


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


def part(a, x, i, degree):
    return sum(a[k] * x**(i*k) for k in range(1, degree + 1))


def pack(a, x, degree, width):
    return sum(part(a, x, i, degree) / i for i in range(2, width + 1))


def weighted(a, x, degree, width):
    return sum(k*a[k]*x**(i*k)
               for i in range(2, width + 1) for k in range(1, degree + 1))


def main():
    x = Q(".248")
    y = Q(".243")
    z = Q(".238")
    R, S, DR, DS = map(Q, (".0395", ".0418", ".093", ".104"))
    tiny = Q(".000001")
    tail = 2 * Q("1.25") * tiny
    show("mass induction", 1 + Q("1.25") * Q("1.75") / 9, Q("1.25"))
    show("large degree multiplier", 41 * Q(".625")**41, tiny)
    show("large substitution multiplier", Q(".5")**23, tiny)
    f, h = counts(0, 40)
    t = [0] + h[:-1]
    for name, a, p, d in (("R", t, R, DR), ("S", f, S, DS)):
        show(name + " including tail", pack(a, x, 40, 24) + tail, p)
        show("theta " + name + " including tail", weighted(a, x, 40, 24) + tail, d)
    f, h = counts(3, 4)
    t = [0] + h[:-1]
    show("lower R(.243)", pack(t, y, 4, 7), Q(".0375"), False)
    show("lower F2(.243)", part(f, y, 2, 4), Q(".067"), False)
    show("lower F3(.243)", part(f, y, 3, 4), Q(".014"), False)
    show("lower F2(.238)", part(f, z, 2, 4), Q(".056"), False)

    E, G = Q("1.965"), Q("2.75")
    show("exp(.55)", lo(Q(".55")), Q("1.73"), False)
    show("exp(.675)", hi(Q(".675")), E)
    show("G max", hi(E - 1 + S), G)
    show("P max", R + x * G, Q(".73"))
    show("P at y = 0", R + x * hi(S), Q(".30"))
    show("radial P", DR / x + G*(1+DS), Q("3.5"))
    show("radial Py", E*G*(1+DS), Q(6))
    show("angular P", DR / x + G*DS, Q(".67"))
    show("angular Py", E*G*DS, Q(".67"))
    show("Pyy max", x * G * (E + E**2), Q(4))
    show("Pyyy max", x * G * (E + 3*E**2 + E**3), Q(15))
    show("curvature extra", Q(".234") * Q("1.73")**3, Q("1.2"), False)
    show("lower G3", (Q("1.73")**3+3*Q("1.73")+2)/6, Q(2), False)
    show("subcritical test", R*(z/x)**2 + z*hi(hi(Q(".59"))-1+S*(z/x)**2), Q(".59"))
    show("left slope", y*hi(Q(".58"))*hi(hi(Q(".58"))-1+S), Q(1))
    show("right slope", z*lo(Q(".625"))*(lo(Q(".625"))**2+Q("1.056"))/2, Q(1), False)
    e = Q("1.844")
    show("tangent exponential", lo(Q(".612")), e, False)
    intercept = Q(".0375") + y*(e**3 + 3*Q("1.067")*e + 2*Q("1.014"))/6
    derivative = y*e*(e**2 + Q("1.067"))/2
    show("tangent slope", derivative, Q(1), False)
    show("tangent margin at .58", intercept - Q(".032")*derivative - Q(".58"),
         Q(".0006"), False)
    show("angular gain", Q(".96")*Q(".47")-Q(".25")*Q(".73")-Q(".67")*x,
         Q(".09"), False)
    show("cut lower margin", 1/x - 2*E, Q(".1"), False)
    show("cut upper margin", 3*Q("1.73")*Q(".99") - 1/z, Q(".1"), False)
    show("outer decay at 1024", 32*Q("1.02")**1024, 12000*Q(1024)**2, False)
    show("decay ratio bound", Q(1025,1024)**2, Q("1.02"))


if __name__ == "__main__":
    main()
