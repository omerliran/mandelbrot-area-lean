module

public import MandelbrotArea.SharpDrift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One real trajectory approximates any countable prescription simultaneously
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

public lemma approximate_prefix (x : ℕ → ℝ) (n : ℕ) (M : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ t, M ≤ t ∧ ∀ i < n, |wave i t - x i| < ε := by
  induction n generalizing M ε with
  | zero => exact ⟨M,le_rfl,fun i h ↦ (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨t,p,d⟩ := ih (max (max M 1) (max |x n| (8*π/(ε/2)))) (half_pos e)
    rw [max_le_iff,max_le_iff,max_le_iff] at p
    have k := p.1.2
    obtain ⟨u,j,h,a⟩ := tune n k p.2.1
    refine ⟨u,p.1.1.trans j,fun i q ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ q) with v | rfl
    · have z : 8*π/t ≤ ε/2 := by
        rw [div_le_iff₀ (by linarith : 0 < t),mul_comm (ε/2)]
        exact (div_le_iff₀ (half_pos e)).mp p.2.2
      exact (abs_sub_le _ (wave i t) _).trans_lt
        ((add_lt_add_of_le_of_lt ((drift k j v h).trans z) (d i v)).trans_eq (add_halves _))
    rw [a,sub_self,abs_zero]
    exact e

public theorem dense_waves (x : ℕ → ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n i ↦ wave i (t n)) atTop (𝓝 x) := by
  choose t ht hp using fun n : ℕ ↦ approximate_prefix x n n
    (by positivity : (0:ℝ) < 1/((n:ℝ)+1))
  refine ⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall fun n ↦ dist_nonneg
  filter_upwards [eventually_gt_atTop i] with n h
  rw [Real.dist_eq]
  exact (hp n i h).le

public theorem dense_code {α : Type} [Encodable α] (x : α → ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n i ↦ wave (Encodable.encode i) (t n)) atTop (𝓝 x) := by
  obtain ⟨t,h,k⟩ := dense_waves (extend Encodable.encode x (fun _ ↦ 0))
  refine ⟨t,h,tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have y := tendsto_pi_nhds.mp k (Encodable.encode i)
  rw [Encodable.encode_injective.extend_apply] at y
  exact y

end
end MandelbrotArea.Sharp
