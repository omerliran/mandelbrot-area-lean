module

public import MandelbrotArea.CircleLocalization
public import MandelbrotArea.CircleMeans
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact square sum for the atomic resolvent

The uniform Cesàro estimate controls tails of the mass distribution. Energy
has an ordinary limit by the finite balance, so its Cesàro limit determines
the full limit.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


namespace Impulse

variable (h : Impulse D C f)
include h

public lemma weighted_decay (a : Phase) :
    Tendsto (fun n ↦ D.weight a * ‖state f a n‖^2) atTop (𝓝 0) := by
  rcases (D.nonneg a).eq_or_lt with e | p
  · simp [← e]
  have t := ((h.atom_zero a).norm.pow 2).div_const (D.weight a)
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,norm_zero,
    zero_pow (by decide : 2 ≠ 0),zero_div] at t
  exact t.congr' (Eventually.of_forall fun n ↦ by field_simp)

public theorem mean_zero :
    Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, D.energy f i)
      atTop (𝓝 0) := by
  let v := fun (n : ℕ) (w : Phase) ↦
    (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, D.weight w * ‖state f w i‖^2
  have t (w : Phase) : Tendsto (fun n ↦ v n w) atTop (𝓝 0) := (h.weighted_decay w).cesaro
  have b : ∀ᶠ n : ℕ in atTop, ∀ w, ‖v n w‖ ≤ D.weight w * (C/(C-D.mass))^2 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn w
    have p : 0 < (n:ℝ) := by positivity
    have u := D.nonneg w
    unfold v
    rw [← Finset.mul_sum,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ p,
      mul_left_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (h.uniform w n) u
  have r := tendsto_tsum_of_dominated_convergence
    (D.finite.mul_right ((C/(C-D.mass))^2)) (g := fun _ ↦ 0) (f := v) t b
  simp only [tsum_zero] at r
  apply r.congr'
  refine Eventually.of_forall fun n ↦ ?_
  dsimp only [v,Distribution.energy]
  rw [tsum_mul_left,Summable.tsum_finsetSum (fun i _ ↦ D.energy_sum f i)]

public theorem dissipates : Tendsto (D.energy f) atTop (𝓝 0) := by
  let l := C - (C-D.mass) * ∑' j, ‖f j‖^2
  have t : Tendsto (D.energy f) atTop (𝓝 l) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have u := (h.square_sum.hasSum.tendsto_sum_nat.const_mul (C-D.mass)).const_sub C
    apply ((tendsto_add_atTop_iff_nat 1).mpr u).congr'
    exact Eventually.of_forall fun n ↦ (eq_sub_of_add_eq (h.account n)).symm
  rwa [tendsto_nhds_unique t.cesaro h.mean_zero] at t

public theorem energy_identity :
    (∑' n, ‖f n‖^2) = C / (C-D.mass) := by
  apply (eq_div_iff (sub_pos.mpr h.gap).ne').mpr
  rw [mul_comm]
  have t := h.dissipates.add (h.square_sum.hasSum.tendsto_sum_nat.const_mul (C-D.mass))
  rw [zero_add] at t
  apply tendsto_nhds_unique t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (h.account n).symm

end Impulse

end
end MandelbrotArea.Periods.Resolvent
