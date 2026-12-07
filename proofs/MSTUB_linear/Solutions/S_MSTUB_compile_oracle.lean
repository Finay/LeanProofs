import Definitions.Def_MSTUB_Defs
import Theorems.Thm_MSTUB_msf_unique

namespace MSTUB.CompileAux

/-- Substitute output leaves of a tree over `k` copied edges by trees over the `m` input edges. -/
noncomputable def substD {k m : ℕ} {α : Type} (f : Fin k → Fin m) (g : Finset (Fin k) → MSTUB.DTree m α) :
    MSTUB.DTree k (Finset (Fin k)) → MSTUB.DTree m α
  | .leaf S => g S
  | .cmp i j l r => .cmp (f i) (f j) (substD f g l) (substD f g r)

theorem substD_eval {k m : ℕ} {α : Type} (f : Fin k → Fin m) (g : Finset (Fin k) → MSTUB.DTree m α)
    (w : Fin m → ℝ) (T : MSTUB.DTree k (Finset (Fin k))) :
    (substD f g T).eval w = (g (T.eval (w ∘ f))).eval w ∧
    (substD f g T).cost w = T.cost (w ∘ f) + (g (T.eval (w ∘ f))).cost w := by
  induction T with
  | leaf S => simp [substD, MSTUB.DTree.eval, MSTUB.DTree.cost]
  | cmp i j l r ihl ihr =>
    by_cases h : w (f i) < w (f j)
    · simp [substD, MSTUB.DTree.eval, MSTUB.DTree.cost, h, ihl.1, ihl.2]; omega
    · simp [substD, MSTUB.DTree.eval, MSTUB.DTree.cost, h, ihr.1, ihr.2]; omega

/-- Inline every oracle call of size `< M` by the given MSF trees. -/
noncomputable def compile {m : ℕ} {α : Type} (M : ℕ)
    (P : ∀ (n' k : ℕ) (_ : Fin k → Fin n' × Fin n'), k < M → MSTUB.DTree k (Finset (Fin k))) :
    MSTUB.OTree m α → MSTUB.DTree m α
  | .leaf a => .leaf a
  | .cmp i j l r => .cmp i j (compile M P l) (compile M P r)
  | .msf n' k ends' idx cont =>
    if h : k < M then substD idx (fun S => compile M P (cont S)) (P n' k ends' h)
    else compile M P (cont ∅)

theorem msfOf_eq {n' k : ℕ} (ends' : Fin k → Fin n' × Fin n') (w' : Fin k → ℝ)
    (hw : Function.Injective w') (S : Finset (Fin k)) (hS : MSTUB.IsMSF ends' w' S) :
    MSTUB.msfOf ends' w' = S := by
  have hex : ∃ S, MSTUB.IsMSF ends' w' S := ⟨S, hS⟩
  unfold MSTUB.msfOf
  rw [dif_pos hex]
  exact MSTUB.msf_unique ends' w' hw _ _ (Classical.choose_spec hex) hS

end MSTUB.CompileAux

open MSTUB.CompileAux in
theorem CGSol.S_MSTUB_compile_oracle.solution {α : Type} (K M : ℕ)
    (hK : ∀ (n' k : ℕ) (ends' : Fin k → Fin n' × Fin n'), k < M →
      ∃ T : MSTUB.DTree k (Finset (Fin k)),
        ∀ w' : Fin k → ℝ, Function.Injective w' → T.cost w' ≤ K * k ∧ MSTUB.IsMSF ends' w' (T.eval w'))
    {m : ℕ} (T : MSTUB.OTree m α) (hT : ∀ w : Fin m → ℝ, Function.Injective w → T.oracleEdges w < M) :
    ∃ D : MSTUB.DTree m α, ∀ w : Fin m → ℝ, Function.Injective w →
      D.eval w = T.eval w ∧ D.cost w ≤ T.cmps w + K * T.oracleEdges w := by
  let P : ∀ (n' k : ℕ) (_ : Fin k → Fin n' × Fin n'), k < M → MSTUB.DTree k (Finset (Fin k)) :=
    fun n' k e h => Classical.choose (hK n' k e h)
  have hP : ∀ n' k e h, ∀ w' : Fin k → ℝ, Function.Injective w' →
      (P n' k e h).cost w' ≤ K * k ∧ MSTUB.IsMSF e w' ((P n' k e h).eval w') :=
    fun n' k e h => Classical.choose_spec (hK n' k e h)
  refine ⟨compile M P T, fun w hw => ?_⟩
  have key : ∀ T : MSTUB.OTree m α, T.oracleEdges w < M →
      (compile M P T).eval w = T.eval w ∧
        (compile M P T).cost w ≤ T.cmps w + K * T.oracleEdges w := by
    intro T
    induction T with
    | leaf a => intro _; simp [compile, MSTUB.DTree.eval, MSTUB.DTree.cost, MSTUB.OTree.eval]
    | cmp i j l r ihl ihr =>
      intro hlt
      by_cases h : w i < w j
      · simp only [MSTUB.OTree.oracleEdges, h, if_true] at hlt
        obtain ⟨h1, h2⟩ := ihl hlt
        simp only [compile, MSTUB.DTree.eval, MSTUB.DTree.cost, MSTUB.OTree.eval, MSTUB.OTree.cmps,
          MSTUB.OTree.oracleEdges, h, if_true, h1]
        refine ⟨trivial, by omega⟩
      · simp only [MSTUB.OTree.oracleEdges, h, if_false] at hlt
        obtain ⟨h1, h2⟩ := ihr hlt
        simp only [compile, MSTUB.DTree.eval, MSTUB.DTree.cost, MSTUB.OTree.eval, MSTUB.OTree.cmps,
          MSTUB.OTree.oracleEdges, h, if_false, h1]
        refine ⟨trivial, by omega⟩
    | msf n' k ends' idx cont ih =>
      intro hlt
      simp only [MSTUB.OTree.oracleEdges] at hlt
      have hk : k < M := by omega
      have hwi : Function.Injective (w ∘ idx) := hw.comp idx.injective
      obtain ⟨hc, hmsf⟩ := hP n' k ends' hk (w ∘ idx) hwi
      have heq : (P n' k ends' hk).eval (w ∘ idx) = MSTUB.msfOf ends' (w ∘ idx) :=
        (msfOf_eq ends' (w ∘ idx) hwi _ hmsf).symm
      obtain ⟨e1, e2⟩ := substD_eval idx (fun S => compile M P (cont S)) w (P n' k ends' hk)
      obtain ⟨i1, i2⟩ := ih (MSTUB.msfOf ends' (w ∘ idx)) (by omega)
      simp only [compile, dif_pos hk, MSTUB.OTree.eval, MSTUB.OTree.cmps, MSTUB.OTree.oracleEdges]
      rw [e1, e2, heq, i1]
      refine ⟨rfl, ?_⟩
      rw [Nat.mul_add]
      omega
  exact key T (hT w hw)
