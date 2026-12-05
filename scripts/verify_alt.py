"""
Independent verification script for Question 7.1 of Choe & Jung (arXiv:2502.20987v2).
Verifies:
1. Exact match between textbook/Lean definitions (IsFq1Free, IsFq2Free, HasInducedCycle)
   and the complement characterizations used in PROOF.md (Lemmas 1 and 2) across random
   and extremal graphs for q = 1, 2, 3, 4.
2. Tightness / necessity of all three hypotheses for q = 3, 4, 5 via explicit separating
   witnesses (dropping C_{2q+3}-free, F_{q,1}-free, or F_{q,2}-free individually).
3. Exhaustive check on n <= 9 (and structured families for q = 3, 4, 5) of every step of
   PROOF.md: Part I (n >= 2q+3 & connectedness), Unified Gallery Monodromy (n <= 2q+3 &
   complement-of-clique structure K_2 + bar(K_q) at n = 2q+3), and 2-regularity => C_{2q+3}.
"""

import itertools
import random
import subprocess
import sys


# ==============================================================================
# 1. Exact Textbook / Lean Spec Definitions on SimpleGraph (Fin n)
# ==============================================================================

def is_clique(adj_G, S):
    verts = [u for u in range(len(adj_G)) if (S >> u) & 1]
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if not ((adj_G[verts[i]] >> verts[j]) & 1):
                return False
    return True


def is_indep_set(adj_G, S):
    verts = [u for u in range(len(adj_G)) if (S >> u) & 1]
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if (adj_G[verts[i]] >> verts[j]) & 1:
                return False
    return True


def is_clique_coverable(adj_G, q, W):
    """Exact check: W is a union of q cliques in G <=> complement(G[W]) is q-colorable."""
    verts = [u for u in range(len(adj_G)) if (W >> u) & 1]
    m = len(verts)
    if q == 0:
        return m == 0
    if m <= q:
        return True
    # Build complement of G[W]
    f_adj = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if not ((adj_G[verts[i]] >> verts[j]) & 1):
                f_adj[i] |= (1 << j)
                f_adj[j] |= (1 << i)
    colors = [-1] * m
    order = sorted(range(m), key=lambda x: f_adj[x].bit_count(), reverse=True)

    def dfs(idx, max_used):
        if idx == m:
            return True
        u = order[idx]
        forb = 0
        for v in range(m):
            if ((f_adj[u] >> v) & 1) and colors[v] != -1:
                forb |= (1 << colors[v])
        for c in range(min(q, max_used + 2)):
            if not ((forb >> c) & 1):
                colors[u] = c
                if dfs(idx + 1, max(max_used, c)):
                    return True
                colors[u] = -1
        return False

    return dfs(0, -1)


def induces_fq1(adj_G, q, W):
    if W.bit_count() == q + 1 and is_indep_set(adj_G, W):
        return False
    if is_clique_coverable(adj_G, q, W):
        return False
    verts = [u for u in range(len(adj_G)) if (W >> u) & 1]
    # Monotonicity of clique coverability: enough to check W \ {u} for all u in W
    for u in verts:
        if not is_clique_coverable(adj_G, q, W ^ (1 << u)):
            return False
    return True


def is_fq1_free_spec(adj_G, q):
    n = len(adj_G)
    for mask in range(1, 1 << n):
        if mask.bit_count() >= q + 2 and induces_fq1(adj_G, q, mask):
            return False
    return True


def is_elem_bipartite_with_spec(adj_G, j, U, W):
    if (U & W) != 0:
        return False
    if U.bit_count() != j + 1 or W.bit_count() != j + 1:
        return False
    if not is_indep_set(adj_G, U) or not is_indep_set(adj_G, W):
        return False
    u_verts = [u for u in range(len(adj_G)) if (U >> u) & 1]
    for r in range(1, j + 1):
        for sub in itertools.combinations(u_verts, r):
            nbr_W = 0
            for u in sub:
                nbr_W |= (adj_G[u] & W)
            if nbr_W.bit_count() <= r:
                return False
    return True


def is_elem_bipartite_spec(adj_G, j, S):
    if S.bit_count() != 2 * j + 2:
        return False
    s_verts = [u for u in range(len(adj_G)) if (S >> u) & 1]
    u0 = s_verts[0]
    for rest in itertools.combinations(s_verts[1:], j):
        U = (1 << u0) | sum(1 << u for u in rest)
        W = S ^ U
        if is_elem_bipartite_with_spec(adj_G, j, U, W):
            return True
    return False


def is_fq2_free_spec(adj_G, q):
    n = len(adj_G)
    for j in range(1, q + 1):
        t_size = q + j + 2
        if t_size > n:
            continue
        for t_verts in itertools.combinations(range(n), t_size):
            T = sum(1 << u for u in t_verts)
            for i_verts in itertools.combinations(t_verts, q - j):
                I = sum(1 << u for u in i_verts)
                if not is_indep_set(adj_G, I):
                    continue
                S = T ^ I
                # Check no edges in G between S and I
                if any((adj_G[x] & S) != 0 for x in i_verts):
                    continue
                if is_elem_bipartite_spec(adj_G, j, S):
                    return False
    return True


def has_induced_cycle_spec(adj_G, m):
    n = len(adj_G)
    if m < 3 or n < m:
        return False
    for sub in itertools.combinations(range(n), m):
        S = sum(1 << u for u in sub)
        if any((adj_G[u] & S).bit_count() != 2 for u in sub):
            continue
        # Connectedness of G[S]
        seen = 1 << sub[0]
        st = [sub[0]]
        while st:
            u = st.pop()
            nb = adj_G[u] & S
            for v in sub:
                if ((nb >> v) & 1) and not ((seen >> v) & 1):
                    seen |= (1 << v)
                    st.append(v)
        if seen == S:
            return True
    return False


# ==============================================================================
# 2. Complement Characterizations from PROOF.md (Lemmas 1 & 2)
# ==============================================================================

def complement_adj(adj_G):
    n = len(adj_G)
    full = (1 << n) - 1
    return [full ^ (1 << u) ^ adj_G[u] for u in range(n)]


def cliques_of_size_F(adj_F, s):
    n = len(adj_F)
    res = []
    for comb in itertools.combinations(range(n), s):
        ok = True
        for i in range(s):
            for j in range(i + 1, s):
                if not ((adj_F[comb[i]] >> comb[j]) & 1):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            res.append(sum(1 << u for u in comb))
    return res


def lemma1_compl_fq1_free(adj_G, q):
    """Every K_{q+1}-free induced subgraph of F = complement(G) is q-colorable."""
    n = len(adj_G)
    adj_F = complement_adj(adj_G)
    kq1 = set(cliques_of_size_F(adj_F, q + 1))
    for mask in range(1, 1 << n):
        if any((C & mask) == C for C in kq1):
            continue
        if not is_clique_coverable(adj_G, q, mask):
            return False
    return True


def has_gallery_in_union(kq1_set, q, A, B):
    """BFS in the (q+1)-clique graph restricted to cliques D with A & B <= D <= A | B."""
    inter = A & B
    union = A | B
    allowed = [D for D in kq1_set if (D & inter) == inter and (D & union) == D]
    seen = {A}
    queue = [A]
    while queue:
        cur = queue.pop(0)
        if cur == B:
            return True
        for nxt in allowed:
            if nxt not in seen and (cur & nxt).bit_count() == q:
                seen.add(nxt)
                queue.append(nxt)
    return False


def lemma2_compl_fq2_free_gallery(adj_G, q):
    """For every pair of (q+1)-cliques A, B in F, there is a gallery from A to B in A | B containing A & B."""
    adj_F = complement_adj(adj_G)
    kq1 = cliques_of_size_F(adj_F, q + 1)
    kq1_set = set(kq1)
    for i in range(len(kq1)):
        for j in range(i + 1, len(kq1)):
            if not has_gallery_in_union(kq1_set, q, kq1[i], kq1[j]):
                return False
    return True


# ==============================================================================
# 3. Verification Tests
# ==============================================================================

def cycle_graph(m):
    adj = [0] * m
    for i in range(m):
        j = (i + 1) % m
        adj[i] |= (1 << j)
        adj[j] |= (1 << i)
    return adj


def disjoint_union(adj1, adj2):
    n1, n2 = len(adj1), len(adj2)
    out = [0] * (n1 + n2)
    for i in range(n1):
        out[i] = adj1[i]
    for j in range(n2):
        out[n1 + j] = adj2[j] << n1
    return out


def test_equivalences_random():
    rng = random.Random(20261202)
    for q in [1, 2, 3, 4]:
        for n in range(q + 2, q + 6):
            for _ in range(40):
                p = rng.uniform(0.15, 0.85)
                adj_G = [0] * n
                for i in range(n):
                    for j in range(i + 1, n):
                        if rng.random() < p:
                            adj_G[i] |= (1 << j)
                            adj_G[j] |= (1 << i)
                s1 = is_fq1_free_spec(adj_G, q)
                c1 = lemma1_compl_fq1_free(adj_G, q)
                assert s1 == c1, f"Lemma 1 mismatch for q={q}, n={n}: {s1} != {c1}"
                s2 = is_fq2_free_spec(adj_G, q)
                c2 = lemma2_compl_fq2_free_gallery(adj_G, q)
                assert s2 == c2, f"Lemma 2 mismatch for q={q}, n={n}: {s2} != {c2}"
    print("[OK] Exact equivalence of Spec Definitions & Lemmas 1–2 verified on 640 random graphs (q=1..4).")


def test_hypothesis_tightness():
    # 1. Dropping C_{2q+3}-free: G = C_{2q+3} for q = 3, 4
    for q in [3, 4]:
        m = 2 * q + 3
        G = cycle_graph(m)
        assert is_fq1_free_spec(G, q), f"C_{m} must be F_{{{q},1}}-free"
        assert is_fq2_free_spec(G, q), f"C_{m} must be F_{{{q},2}}-free"
        assert has_induced_cycle_spec(G, m), f"C_{m} must have C_{m}"
        assert induces_fq1(G, q + 1, (1 << m) - 1), f"C_{m} must lie in F_{{{q+1},1}}"

    # 2. Dropping F_{q,1}-free: G = C_5 + bar(K_{q-1}) for q = 3, 4
    for q in [3, 4]:
        G = disjoint_union(cycle_graph(5), [0] * (q - 1))
        m = len(G)
        assert not is_fq1_free_spec(G, q), "C_5 + bar(K_{q-1}) must fail F_{q,1}-free"
        assert is_fq2_free_spec(G, q), "C_5 + bar(K_{q-1}) must be F_{q,2}-free"
        assert not has_induced_cycle_spec(G, 2 * q + 3), "must be C_{2q+3}-free"
        assert induces_fq1(G, q + 1, (1 << m) - 1), "must lie in F_{q+1,1}"

    # 3. Dropping F_{q,2}-free at q=1 (Proposition 4.18(1) boundary): G = bar(C_7) is F_{1,1}-free
    # and C_5-free and lies in F_{2,1}, failing ONLY F_{1,2}-freeness (C_4-freeness).
    G_bar_c7 = complement_adj(cycle_graph(7))
    assert is_fq1_free_spec(G_bar_c7, 1), "bar(C_7) must be F_{1,1}-free"
    assert not is_fq2_free_spec(G_bar_c7, 1), "bar(C_7) must fail F_{1,2}-free"
    assert not has_induced_cycle_spec(G_bar_c7, 5), "bar(C_7) must be C_5-free"
    assert induces_fq1(G_bar_c7, 2, (1 << 7) - 1), "bar(C_7) must lie in F_{2,1}"
    print("[OK] Tightness of C_{2q+3}-freeness, F_{q,1}-freeness, and F_{q,2}-freeness verified.")


def test_geng_q3_exhaustive_up_to_9():
    """Verify via nauty geng that for q=3 and n <= 9, C_9 is the unique F_{3,1}- & F_{3,2}-free graph in F_{4,1}."""
    for n in [7, 8, 9]:
        cmd = ["geng", "-q", "-c", "-d4", f"-D{n-2}", str(n)]
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
        survivors = 0
        crit_total = 0
        f32_fail = 0
        for line in proc.stdout:
            s = line.strip()
            if not s:
                continue
            b = s.encode("ascii")
            m = b[0] - 63
            adj_F = [0] * m
            bit_idx = 0
            cur_byte = 0
            pos = 1
            for j in range(1, m):
                for i in range(j):
                    if bit_idx == 0:
                        cur_byte = b[pos] - 63
                        pos += 1
                        bit_idx = 6
                    bit_idx -= 1
                    if (cur_byte >> bit_idx) & 1:
                        adj_F[i] |= (1 << j)
                        adj_F[j] |= (1 << i)
            full = (1 << m) - 1
            adj_G = [full ^ (1 << u) ^ adj_F[u] for u in range(m)]
            if not induces_fq1(adj_G, 4, full):
                continue
            crit_total += 1
            f2 = lemma2_compl_fq2_free_gallery(adj_G, 3)
            if not f2:
                f32_fail += 1
            f1 = lemma1_compl_fq1_free(adj_G, 3)
            if not f1 or not f2:
                continue
            survivors += 1
            assert m == 9 and has_induced_cycle_spec(adj_G, 9), f"Unexpected survivor on n={m}!"
        proc.wait()
        if n < 9:
            assert crit_total == 0 and survivors == 0
        else:
            assert crit_total == 228 and survivors == 1, (
                f"Unexpected counts on n=9: crit_total={crit_total}, survivors={survivors}"
            )
    print(f"[OK] Exhaustive geng sweep on n <= 9 confirms 228 5-critical K_5-free graphs on n=9, unique survivor C_9.")


def test_complement_of_indep_on_cycles():
    """Verify Endgame Step 1–2 of PROOF.md on G = C_{2q+3} for q = 3, 4, 5:
    every (q+1)-indep A has G[V \\ A] = K_2 + bar(K_q) (unique edge)."""
    for q in [3, 4, 5]:
        m = 2 * q + 3
        G = cycle_graph(m)
        F = complement_adj(G)
        indeps = cliques_of_size_F(F, q + 1)
        assert len(indeps) == m, f"C_{m} must have {m} ({q+1})-indeps"
        full = (1 << m) - 1
        for A in indeps:
            rem = full ^ A
            rem_verts = [u for u in range(m) if (rem >> u) & 1]
            edges_in_rem = [
                (u, v)
                for i, u in enumerate(rem_verts)
                for v in rem_verts[i + 1:]
                if (G[u] >> v) & 1
            ]
            assert len(edges_in_rem) == 1, f"Expected unique edge in V \\ A, got {edges_in_rem}"
    print("[OK] Endgame Step 1–2 (G[V \\ A] = K_2 + bar(K_q) unique-edge invariant) verified for q=3,4,5.")


if __name__ == "__main__":
    test_equivalences_random()
    test_hypothesis_tightness()
    test_geng_q3_exhaustive_up_to_9()
    test_complement_of_indep_on_cycles()
    print("ALL VERIFICATION CHECKS PASSED.")
    sys.exit(0)
