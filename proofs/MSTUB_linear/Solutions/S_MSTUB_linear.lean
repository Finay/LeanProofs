import Theorems.Thm_MSTUB_reduce_step
import Theorems.Thm_MSTUB_compile_oracle

/-! Sketch of `MSTUB.linear` (Khanna–Putterman–Song §4, proof of Theorem 4.1).

`reduce_step` is one level of Algorithm 2 as an oracle tree: O(m) comparisons, and all exact-MSF
calls (the certificate's own calls plus the recursive call on `F ∪ U(F)`) total at most `m/2`
edges. Strong induction on `m` with `K = 2C`: the induction hypothesis is exactly the hypothesis
of `compile_oracle` with `M = m`, which inlines the oracle calls at cost `≤ C m + K (m/2) = K m`. -/

namespace MSTUB.LinearSketch

theorem msf_empty {n : ℕ} (ends : Fin 0 → Fin n × Fin n) (w : Fin 0 → ℝ) :
    MSTUB.IsMSF ends w ∅ := by
  refine ⟨⟨fun e he => by simp at he, fun e => Fin.elim0 e⟩, fun S _ => ?_⟩
  simp [Finset.eq_empty_of_isEmpty S]

end MSTUB.LinearSketch

theorem CGSol.S_MSTUB_linear.solution :
    ∃ C : ℕ, ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n),
      ∃ T : MSTUB.DTree m (Finset (Fin m)),
        ∀ w : Fin m → ℝ, Function.Injective w →
          T.cost w ≤ C * m ∧ MSTUB.IsMSF ends w (T.eval w) := by
  obtain ⟨C, hC⟩ := MSTUB.reduce_step
  refine ⟨2 * C, ?_⟩
  intro n m
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    intro ends
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨.leaf ∅, fun w _ => ⟨by simp [MSTUB.DTree.cost],
        by simpa [MSTUB.DTree.eval] using MSTUB.LinearSketch.msf_empty ends w⟩⟩
    · obtain ⟨T, hT⟩ := hC n m ends
      have hK : ∀ (n' k : ℕ) (ends' : Fin k → Fin n' × Fin n'), k < m →
          ∃ T : MSTUB.DTree k (Finset (Fin k)),
            ∀ w' : Fin k → ℝ, Function.Injective w' →
              T.cost w' ≤ 2 * C * k ∧ MSTUB.IsMSF ends' w' (T.eval w') :=
        fun n' k ends' hk => ih k hk n' ends'
      obtain ⟨D, hD⟩ := MSTUB.compile_oracle (2 * C) m hK T
        (fun w hw => by have := (hT w hw).2.1; omega)
      refine ⟨D, fun w hw => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hT w hw
      obtain ⟨e1, e2⟩ := hD w hw
      refine ⟨?_, by rw [e1]; exact h3⟩
      calc D.cost w ≤ T.cmps w + 2 * C * T.oracleEdges w := e2
        _ = T.cmps w + C * (2 * T.oracleEdges w) := by ring
        _ ≤ C * m + C * m := Nat.add_le_add h1 (Nat.mul_le_mul_left C h2)
        _ = 2 * C * m := by ring
