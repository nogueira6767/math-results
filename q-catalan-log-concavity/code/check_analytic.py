"""Second, separately written check of the two analytic inequalities (ball arithmetic, python-flint/Arb).

Range A (ns >= 4) and range B (0 <= ns <= 4, n >= 2000) of the paper. Prints OK or raises.
All integrals are bounded by summing interval boxes, except G2, G3 at cell centres (acb.integral).
"""
from flint import arb, acb, fmpq, ctx
from fractions import Fraction
from math import factorial, comb
ctx.prec = 70
PI = arb.pi()
def box(a, b): return arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12) + 1e-300)
def hi(x): return float(arb(x).upper()) * (1 + 1e-13) + 1e-14 if arb(x).upper() > 0 else float(arb(x).upper()) * (1 - 1e-13) + 1e-14
def lo(x): return -hi(-x)
def gauss_tail(a, c):  # int_a^oo t^2 exp(-c t^2) dt
    return a * (-c * a * a).exp() / (2 * c) + PI.sqrt() * (a * c.sqrt()).erfc() / (4 * c * c.sqrt())

# ---------- Range A ----------
def rangeA(M, u0, tb):
    M = arb(M); u0 = arb(u0)
    Phi = (-u0).exp() * (u0 * u0 + 2 * u0 + 2) / (1 - (-u0).exp()) ** 2
    num = 4 / (u0.exp() - 1)
    T1 = (3 / PI).root(3) * M.root(6); A = PI * PI / 6
    N = 3000; main = arb(0); top = lo(T1)
    for i in range(N):
        t = box(top * i / N, top * (i + 1) / N)
        v = (-A * t * t).exp() * (A * t ** 3 / M.sqrt()).cos() * t * t * (1 - t * t / (12 * M ** 3))
        main += max(0.0, lo(v)) * arb(top) / N
    c = arb("1.32") / (1 + arb(tb) ** 2) - Phi
    assert c > 0
    rem = (1 + arb(tb) ** 2).sqrt() * gauss_tail(T1, c)
    N = 4000; w = (6 - tb) / N
    for i in range(N):
        t = box(tb + i * w, tb + (i + 1) * w)
        a, b = Phi * t * t, num
        m = min(hi(a), hi(b))
        e = arb("1.32") * t * t / (1 + t * t) - m
        assert M * e > 1.5                      # so M^{3/2} e^{-Me} decreases in M
        rem += M ** arb("1.5") * (-M * e).exp() * (1 + t * t).sqrt() * t * t * arb(w)
    far = 4 * PI * M ** arb("4.5") * (1 + PI ** 2 * M ** 2).sqrt() * (-M * (arb("0.95") - num)).exp()
    assert M * (arb("0.95") - num) > 5.5
    assert main > rem + far
    print(f"range A, M>={M.str(4)}, u>={u0.str(3)}: main >= {main.str(5)}, rest <= {(rem+far).str(5)}  OK")

# ---------- Range B ----------
# h(z) = log(sinh(z/2)/(z/2)).  G2(w)=int_0^1 y^2 h''(yw)dy, G3(w)=int_0^1 y^3 h'''(yw)dy, G4 likewise.
# K(w) = 8 G2(2w) - 2 G2(w),  K'(w) = 16 G3(2w) - 2 G3(w),  K''(w) = 32 G4(2w) - 2 G4(w).
def bern(n, c=[Fraction(1)]):
    while len(c) <= n:
        m = len(c); c.append(-sum(comb(m + 1, k) * c[k] for k in range(m)) / (m + 1))
    return c[n]
J = 50
def series(d):  # coefficients of h^{(d)}: sum_j B_2j/(2j (2j)!) z^{2j}
    out = []
    for j in range(1, J):
        c = bern(2 * j) / (2 * j * factorial(2 * j)); p = 2 * j
        for _ in range(d): c *= p; p -= 1
        out.append((arb(fmpq(c.numerator, c.denominator)), p))
    return out
S = {d: series(d) for d in (2, 3, 4)}
def hd(z, d):
    r = abs(z).upper()
    if r < 4:
        s = acb(0); z2 = z * z
        cs = [x for x in S[d] if x[1] >= 0]
        for c, p in reversed(cs): s = s * z2 + c
        if cs[0][1] == 1: s = s * z
        # tail j>=50: |B_2j|/(2j)! <= 2.1/(2pi)^{2j}; terms (2j)^{d-1} r^{2j-d}/(2pi)^{2j}, ratio <= 1/2
        t = (arb("4.2") * arb(100) ** (d - 1) * (arb(r) / (2 * PI)) ** (100 - d) / (2 * PI) ** d).upper()
        return s + acb(arb(0, t), arb(0, t))
    e = (-z).exp(); q = 1 - e          # h'' = 1/z^2 - e/(1-e)^2 and derivatives
    if d == 2: return 1 / z ** 2 - e / q ** 2
    if d == 3: return -2 / z ** 3 + e * (1 + e) / q ** 3
    return 6 / z ** 4 - e * (1 + 4 * e + e * e) / q ** 4
def G(w, d): return acb.integral(lambda y, _: y ** d * hd(y * w, d), 0, 1, rel_tol=arb(2) ** -25, abs_tol=arb(2) ** -25)
def Gbox(w, d, N=60):
    s = acb(0)
    for i in range(N):
        y = acb(box(i / N, (i + 1) / N)); s += y ** d * hd(y * w, d) / N
    return s
def Kbox2(w): return 32 * Gbox(2 * w, 4) - 2 * Gbox(w, 4)
def sub(i, j, m):                                   # split the box [i/4,(i+1)/4] x [j/4,(j+1)/4] into m x m
    for a in range(m):
        for b in range(m):
            yield acb(box((i + a / m) / 4, (i + (a + 1) / m) / 4), box((j + b / m) / 4, (j + (b + 1) / m) / 4))
C = 16; TM = 40                                     # cells of side 1/16, t up to 2.5
def rangeB(n0=2000):
    n = arb(n0); rad = 2 ** .5 / (2 * C) * (1 + 1e-12); worst = 0
    L2 = {}
    for i in range(16):
        for j in range(10):
            L2[i, j] = max(hi(abs(Kbox2(w))) for w in sub(i, j, 6))
    # sum-versus-integral constants on 0<=y<=2, t<=0.75
    B = V = 0.0; A = 0.0; Ny = 80
    for i in range(16):
        for j in range(10):
            w = acb(box(i / 4, (i + 1) / 4), box(j / 4, (j + 1) / 4))
            A = max(A, 2 * max(hi(abs(hd(2 * v, 2))) for v in sub(i, j, 6)))
            if j < 3:
                v = 0.0
                for k in range(Ny):
                    y = acb(box(2 * k / Ny, 2 * (k + 1) / Ny)); f = hd(y * w, 3)
                    B = max(B, hi(abs(y ** 3 * f)))
                    v += hi(abs(3 * y * y * f + y ** 3 * w * hd(y * w, 4))) * 2 / Ny
                V = max(V, v)
    print("constants: A", round(A, 3), "B", round(B, 3), "V", round(V, 3), "sup|K''|", round(max(L2.values()), 3), flush=True)
    for i in range(4 * C):
        c1 = 0.0; klo = []; khi = []; k1 = []
        for j in range(TM):
            c = acb((i + .5) / C, (j + .5) / C); l2 = L2[i * 4 // C, j * 4 // C]
            d1 = hi(abs(16 * G(2 * c, 3) - 2 * G(c, 3))) + l2 * rad      # sup |K'| on the cell
            k = (8 * G(2 * c, 2) - 2 * G(c, 2)).real
            klo.append(lo(k) - d1 * rad); khi.append(hi(k) + d1 * rad); k1.append(d1)
        c3 = arb(max(k1[:12])) + arb(V + 2 * B) / n
        t1 = (3 * PI / (c3 * n)).root(3); assert t1 < 0.75
        vb = arb(max(khi[:12])) + 4 * arb(A) / n
        # E(t) = int_0^t (t-r) Re K(u+ir) dr >= P(t);  alpha <= E/t^2 on the whole of (0, 2.5]
        al = klo[0] / 2; P = dP = 0.0; h = 1 / C; assert klo[0] > 0
        run = klo[0]
        for j in range(TM):
            if j:
                run = min(run, klo[j])
                m1 = run / 2                                              # E/t^2 >= min Re K /2
                m2 = (P - max(0, -dP) * h - max(0, -klo[j]) * h * h / 2) / ((j + 1) * h) ** 2
                al = min(al, max(m1, m2) * (1 - 1e-9))
            P += dP * h + klo[j] * h * h / 2; dP += klo[j] * h
        al = arb(al) - 2 * arb(A) / n; assert al > 0
        T1 = t1 * n.sqrt(); top = lo(T1); N = 300; main = arb(0)
        for q in range(N):
            t = box(top * q / N, top * (q + 1) / N)
            v = (-vb * t * t / 2).exp() * (c3 * t ** 3 / (6 * n.sqrt())).cos() * t * t * (1 - arb(1) / (12 * n * n))
            main += max(0.0, lo(v)) * arb(top) / N
        rem = gauss_tail(T1, al)
        W = n * arb(2).tanh() / 4 - arb("0.25"); R = 1 / (4 * (arb("1.25") / n).sin())
        far = 4 * PI * n ** arb("4.5") * (2 * n + 1) * arb("4.3") * n.sqrt() * (R - W).exp()
        r = hi((rem + far) / main); worst = max(worst, r)
        assert r < 1, (i, r)
        if i % 8 == 0: print("u", i / C, "ratio", round(r, 4), "alpha", al.str(4), flush=True)
    print("range B: largest rest/main =", round(worst, 4), " OK")
if __name__ == "__main__":
    rangeA("34.8", 10, 0.5); rangeA("200", 4, 0.3); rangeB()
