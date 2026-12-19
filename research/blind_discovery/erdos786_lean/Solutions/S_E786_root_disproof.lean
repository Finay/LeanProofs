import Definitions.Def_E786_Defs
import Definitions.Def_E786_DisproofDefs
import Theorems.Thm_E786_witnesses_lower
import Theorems.Thm_E786_greedy_distinct
import Theorems.Thm_E786_dense_derivation
import Theorems.Thm_E786_bad_pairs
import Theorems.Thm_E786_zstar_step
import Theorems.Thm_E786_prime_overlap
import Theorems.Thm_E786_count_multiples
import Theorems.Thm_E786_theorem_R

open E786

/-! Top layer of the disproof (agent-5's skeleton15.lean, ported to the published cards). -/

lemma E786.root_witnesses_comm (A : Finset ℕ) (N x y : ℕ) :
    witnesses A N x y = witnesses A N y x := by
  unfold witnesses
  ext t
  simp [and_comm]

/-- Witness count for an edge at scale `M = N / L^4`. -/
lemma E786.root_edge_witnesses (A : Finset ℕ) (N κ len x y : ℕ)
    (hL : 16 * κ + 16 ≤ Nat.log 2 N) (hlen : len ≤ κ * (Nat.log 2 N + 1) ^ 3)
    (he : Edge A N (N / (Nat.log 2 N) ^ 4) x y) :
    2 * len + 1 ≤ (witnesses A N x y).card := by
  obtain ⟨hx0, hy0, hxM, hyM, hxy, hyx, hgx, hgy⟩ := he
  set L := Nat.log 2 N with hLdef
  have hM : (N / L ^ 4) * L ^ 4 ≤ N := Nat.div_mul_le_self N (L ^ 4)
  have key : ∀ u v : ℕ, 0 < u → u ≤ v → v ≤ 2 * u → v ≤ N / L ^ 4 →
      Good 4 A N u → Good 4 A N v → 2 * len + 1 ≤ (witnesses A N u v).card := by
    intro u v hu huv hvu hvM hgu hgv
    have h0 := E786.witnesses_lower 4 A N u v 2 (by norm_num) hu huv hvu hgu hgv
    have hv : (0 : ℝ) < v := by
      have : 0 < v := lt_of_lt_of_le hu huv
      exact_mod_cast this
    have hvL : v * L ^ 4 ≤ N := le_trans (Nat.mul_le_mul_right _ hvM) hM
    have hNv : ((L : ℝ)) ^ 4 ≤ (N : ℝ) / v := by
      rw [le_div_iff₀ hv]
      have : ((v * L ^ 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hvL
      push_cast at this
      linarith
    have hlenR : (len : ℝ) ≤ κ * ((L : ℝ) + 1) ^ 3 := by exact_mod_cast hlen
    have hLR : (16 * κ + 16 : ℝ) ≤ L := by exact_mod_cast hL
    have hκ : (0 : ℝ) ≤ κ := by positivity
    have hL4 : (4 : ℝ) ≤ L := by linarith
    have hcube : ((L : ℝ) + 1) ^ 3 ≤ 2 * (L : ℝ) ^ 3 := by nlinarith [sq_nonneg (L : ℝ)]
    have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
    have hmain : 2 * (len : ℝ) + 1 ≤ (L : ℝ) ^ 4 / 4 - 1 := by
      have h1 : (L : ℝ) ^ 4 = (L : ℝ) * (L : ℝ) ^ 3 := by ring
      have h2 : (16 * κ + 16 : ℝ) * (L : ℝ) ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hLR hL3
      have h3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith
      nlinarith
    have hw : 2 * (len : ℝ) + 1 ≤ (witnesses A N u v).card := by
      have : (N : ℝ) / v * (1 - (1 + (2 : ℕ) : ℝ) / (4 : ℕ)) - 1 = (N : ℝ) / v / 4 - 1 := by
        push_cast; ring
      rw [this] at h0
      linarith
    exact_mod_cast hw
  rcases le_total x y with h | h
  · exact key x y hx0 h hyx hyM hgx hgy
  · rw [E786.root_witnesses_comm]
    exact key y x hy0 h hxy hxM hgy hgx

lemma E786.root_not_dense : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (1 - ε₀) * (N : ℝ) ≤ A.card → ¬ E786.Admissible A := by
  obtain ⟨ε₀, hε₀, κ, N₀, hS⟩ := E786.dense_derivation
  refine ⟨ε₀, hε₀, max N₀ (2 ^ (16 * κ + 16)), ?_⟩
  intro N hN A hA hcard
  obtain ⟨a, ha, l, hprod, hedge, hlen⟩ := hS N (le_of_max_le_left hN) A hA hcard
  have hL : 16 * κ + 16 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by norm_num) (le_of_max_le_right hN)
  refine E786.greedy_distinct A N a ha l hprod ?_
  intro e he
  exact E786.root_edge_witnesses A N κ l.length e.1 e.2 hL hlen (hedge e he)

theorem E786.erdos_786_false : ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ E786.Admissible A ∧
        (1 - ε) * (N : ℝ) ≤ (A.card : ℝ)) := by
  intro h
  obtain ⟨ε₀, hε₀, N₀, hN₀⟩ := E786.root_not_dense
  obtain ⟨N₁, hN₁⟩ := h ε₀ hε₀
  obtain ⟨A, hA, hadm, hcard⟩ := hN₁ (max N₀ N₁) (le_max_right _ _)
  exact hN₀ (max N₀ N₁) (le_max_left _ _) A hA hcard hadm
