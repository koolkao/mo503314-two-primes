# Lemma 3 map on K-invariant pairs for the cases raised by the Astra referees (v0.2.1).
# Reuses lemma3() from referee_lemma3.py. Prints (rank, number of unknowns); equal means injective.
ns = {}
exec(open('referee_lemma3.py').read().split('\nfor qs,orders in')[0], ns)  # definitions only, not its test loop
lemma3 = ns['lemma3']
for qs, orders in [([7, 11], [2, 10]), ([7, 13], [2, 12]), ([7, 13], [3, 2]), ([7, 13], [3, 1]), ([7], [1])]:
    rk, n = lemma3(qs, orders)
    print("Lemma3", qs, "|K_j| =", orders, "rank", rk, "of", n, "INJECTIVE" if rk == n else "kernel dim %d" % (n - rk))
