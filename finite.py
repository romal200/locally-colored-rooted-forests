"""Euler recurrences with exact integer division. Only the standard library is used.

Index k stores f[k] and h[k] = t[k+1]. The sentinel m=0 is the unlimited
comparison table, and is never a colour count in the conjecture.
"""
from time import perf_counter


def divide(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError(("nonintegral quotient", a, b))
    return q


def counts(m, N):
    """Return forest and root-deleted tree counts up to degree N."""
    f = [1]
    rows = [[1] for _ in range(m + 1)]
    h = rows[m]
    r = [0] * (N + 1)
    s = [0] * (N + 1)
    for n in range(1, N + 1):
        # r[j] accumulates the divisor sum of d*h[d-1] over d dividing j.
        for j in range(n, N + 1, n):
            r[j] += n * h[n-1]
        f.append(divide(sum(x*y for x, y in zip(f, r[n:0:-1])), n))
        if m == 0:
            for j in range(n, N + 1, n):
                s[j] += n * f[n]
            h.append(divide(sum(x*y for x, y in zip(h, s[n:0:-1])), n))
        else:
            # j*G_j = sum over i=1,...,j of F(z^i)*G_{j-i}.
            rows[0].append(0)
            rows[1].append(f[n])
            for j in range(2, m + 1):
                total = 0
                for i in range(1, j):
                    total += sum(x*y for x, y in zip(f, rows[j-i][n::-i]))
                if n % j == 0:
                    total += f[n//j]
                rows[j].append(divide(total, j))
    return f, h


def check(flo, hlo, fhi, hhi):
    if len({len(flo), len(hlo), len(fhi), len(hhi)}) != 1:
        raise ArithmeticError("table length mismatch")
    for n in range(len(flo)):
        if not (hhi[n] < 3*flo[n] and (n < 11 or 2*fhi[n] < hlo[n])):
            raise ArithmeticError(("inequality failed", n))


if __name__ == "__main__":
    start = perf_counter()
    for cap in (3, 4, 5, 6, 7, 8, 0):
        f, h = counts(cap, 1023)
        if cap == 3:
            pairs = [(f[k], h[k]) for k in (10, 11)]
            if pairs != [(17200, 34395), (61403, 123998)]:
                raise ArithmeticError(("unexpected threshold values", pairs))
            print("At cap 3 the pairs (f[k], t[k+1]) at k=10,11 are", pairs)
        if cap == 8:
            f8, h8 = f, h
        if cap == 0:
            check(f8, h8, f, h)
        else:
            check(f, h, f, h)
        print("PASS", cap or "8 to infinity", "through degree 1023,",
              round(perf_counter() - start, 1), "s cumulative")
