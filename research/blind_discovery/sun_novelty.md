# Novelty check: the Sun blind run's results

This compares the swarm's results (`sun_report.md`) with:
- Hu's proof (arXiv 2609.30339, full text);
- the closest earlier work: K. and T. Hessami Pilehrood and R. Tauraso, arXiv 1108.1893;
- a web search of the Wilf–Zeilberger (WZ) and Apéry-like identity literature.

I read both papers in December 2026 through a fetch agent. It saw about the first 55% of each verbatim, and summaries of the rest. This is a desk check, not an expert's judgment; a packet for an expert is at the end.

## Verdicts

| Swarm result | Closest prior work | Verdict |
|---|---|---|
| **W4** (notes #4, #28): for every n ≥ 1, 17·H⁽⁴⁾_n = 36·Σ_{k≤n} 1/(k⁴·C(2k,k)) + Σ_{k≤n} Q(n,k)/(k²·C(n+k,k)), where Q is an explicit quadratic in harmonic numbers; proved by an order-2 creative-telescoping certificate | **Hessami Pilehroods (WZ):** 4·S₁(N) = 3·Σ H⁽²⁾_{k−1}/(k²·C(2k,k)) − 2·Σ (−1)^k/k⁴ + Σ (−1)^{N+k}·H⁽²⁾_{k−1}/(k²·C(N,k)·C(N+k,k)). **Hu, Lemma 2.2:** the same C(n,k)·C(n+k,k) kernel with a product numerator ∏(1 − x²/j²) | **Not found.** Neither paper has a finite identity that isolates S₁ = Σ 1/(k⁴·C(2k,k)) on its own with the 36/17 normalization. Their kernels have an extra C(n,k) and an alternating sign, and their harmonic numerators are linear, not quadratic. A broader search of WZ and Apéry-like finite identities found nothing equivalent, but this literature is large and partly unindexed. **Plausibly new; needs a specialist.** |
| **Route 1 as a whole:** W4 at n = p − 1, then congruences for multiple harmonic sums (notes #13, #19, #15, #30, #32) | The Hessami Pilehroods prove only 4S₁ − 3S₂ mod p² (their Theorem 1) and leave S₁ mod p² open. Hu proves it by residues. | A **different proof** of the conjecture from Hu's: an uncoloured, purely elementary route. Unless W4 is known, this proof appears to be new. |
| **Route 2** (notes #27, #31): the root is equivalent to one mod-p congruence, proved by deforming the dual sum Σ C(2j,j)/j with a parameter s, giving 6-periodic residues | **Hu, Theorem 2:** S = Σ C(2j,j)/j³·(1/j² + H⁽²⁾_j) ≡ (8/9)·B_{p−5} (mod p), by residues of a z-deformed sum with poles at squares, cos(nπ/3) and sixth roots of unity | **An independent rediscovery of Hu's method.** The same ingredients (parameter deformation, residues at squares, sixth roots of unity) were reached blind. The swarm's target congruence (HR) is a close relative of Hu's S. |
| **Companion congruence:** S₂ = Σ H⁽²⁾_{k−1}/(k²·C(2k,k)) ≡ … (mod p²) (notes #8, #35) | The Hessami Pilehroods' Conjecture 1, which they note is equivalent to Sun's (10) given their Theorem 1; Hu derives it | **Rediscovery,** of the link and of the 26/135 constant. |
| Refinement of the root **mod p³** (note #24, refereed), plus harmonic-sum tables up to weight 7 (#25, #29) | Not in either paper | **Unchecked.** A mod-p³ form is a natural next conjecture, and Sun's lists may contain it. Worth a targeted search before claiming it. |
| An elementary proof of H⁽⁴⁾_{p−1} ≡ (4/5)·p·B_{p−5} (mod p²) from Faulhaber's formula, without Kummer's congruences (#32) | A classical congruence (Glaisher; Z.-H. Sun 2000) | The result is known. The particular elementary proof is probably folklore. |

**Bottom line.** The strongest candidate for a genuinely new contribution is **the identity W4 and the elementary proof of Sun's congruence built on it**. The other results are rediscoveries or known, so on the evidence so far the run achieved independent rediscovery plus one plausibly new identity and proof. Settling the W4 question needs someone who knows the Apéry-like finite-identity literature (Borwein–Bradley, Almkvist–Granville, the Hessami Pilehroods, Tauraso, Z.-W. Sun, Chu).

## Expert-review packet

These are the materials to send to a specialist; sending them is your decision. Everything is in `research/blind_discovery/sun_w4/`:
- `note_04.md`: the statement of W4 and how it was found (exact linear algebra over a 41-term ansatz, verified for n ≤ 90).
- `note_28.md`: the proof (order-2 creative telescoping with an explicit certificate).
- `note_33.md`: an exact symbolic check of the certificate.
- `lean/`: the Lean statement and proof of W4, checked end to end within the assembled proof.
- `note_13.md`, `note_19.md`, `note_15.md`: how W4 at n = p − 1 gives Sun's congruence.
- `note_27.md`, `note_31.md`: route 2, for comparison with Hu.
- `PROOF-TREE.md`: the Lean proof tree of the whole result.

**Questions for the reviewer:**
1. Is W4, or an identity equivalent to it modulo known identities, in the literature?
2. Is the proof of Sun's congruence via W4 known or folklore?
3. Is the mod-p³ refinement (note #24) known or conjectured somewhere?
4. Is any of this worth writing up?

**Who could review it:** Roberto Tauraso, Kh. or T. Hessami Pilehrood, Zhi-Wei Sun, or Dian-Wang Hu. I haven't contacted anyone.

## Sources

- Hu, arXiv 2609.30339 (full text, read in part).
- K. Hessami Pilehrood, T. Hessami Pilehrood and R. Tauraso, arXiv 1108.1893 (v3).
- K. and T. Hessami Pilehrood, "Simultaneous generation for zeta values by the Markov-WZ method", DMTCS 10(3) (2008), arXiv 0801.3310 (abstract only).
- Bailey, Borwein and Bradley, "Experimental determination of Apéry-like identities for ζ(2n+2)", arXiv math/0505270.
