# r(k) = partitions of k without part 1. Exact check of Lemma 4 for k <= 4000.
K = 4001
r = [1] + [0] * K
for j in range(2, K + 1):
    for k in range(j, K + 1): r[k] += r[k - j]
fails = [k for k in range(1, K) if r[k] ** 2 < r[k - 1] * r[k + 1]]
equal = [k for k in range(1, K) if r[k] ** 2 == r[k - 1] * r[k + 1]]
assert fails == list(range(1, 72, 2)) and not equal
print("r(k)^2 < r(k-1) r(k+1) exactly for odd k <= 71; no equalities; k <= 4000  OK")
