module

public import MandelbrotArea.HankelRank
public import MandelbrotArea.RadialGenerating
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The endpoint and the area gap as functions of a single section norm

All constants in the finite section test are independent of the mass. The
density statement is a criterion for a vanishing gap.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


public lemma norm_eq : sectionNorm = total/2 := sharp.csInf_eq

public theorem endpoint :
    Tendsto (fun x ↦ 2 * L x - 4 * L (x^2)) (𝓝[<] 1)
      (𝓝 (π * (1 - (2*sectionNorm)⁻¹))) := by
  rw [norm_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← components_area,
    attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem gap_value :
    volume.real exceptional = π * ((2*sectionNorm)⁻¹ - F 1) := by
  rw [norm_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← exceptional_difference,
    attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem gap_formula :
    Tendsto gridGap atTop (𝓝 (π * ((2*sectionNorm)⁻¹ - F 1))) := by
  rw [← gap_value]
  exact gap_converges

public theorem budget : 2 * sectionNorm * F 1 ≤ 1 := by
  have e : 0 ≤ π * ((2*sectionNorm)⁻¹ - F 1) := by
    rw [← gap_value]
    exact measureReal_nonneg
  have h := sub_nonneg.mp (nonneg_of_mul_nonneg_right e Real.pi_pos)
  rw [← one_div] at h
  have p : 0 < sectionNorm := by rw [norm_eq]; exact scale_pos
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

public theorem saturated_iff : Tendsto gridGap atTop (𝓝 0) ↔ 2*sectionNorm * F 1 = 1 := by
  have p : 0 < sectionNorm := by rw [norm_eq]; exact scale_pos
  have u : Tendsto gridGap atTop (𝓝 0) ↔ π * ((2*sectionNorm)⁻¹ - F 1) = 0 :=
    ⟨fun t ↦ tendsto_nhds_unique gap_formula t,fun e ↦ e ▸ gap_formula⟩
  rw [u,mul_eq_zero,or_iff_right Real.pi_pos.ne',sub_eq_zero,← one_div,
    div_eq_iff (by positivity),eq_comm,mul_comm (F 1)]

public theorem exceptional_iff : volume exceptional = 0 ↔ 2 * scale * F 1 = 1 := by
  rw [← gap_zero_iff,saturated_iff,norm_eq,scale]

public lemma controls_iff (s : ℝ) : Controls s ↔ sectionNorm ≤ s := by
  rw [sectionNorm,sharp.csInf_eq]
  refine ⟨fun h ↦ sharp.2 h,fun h ↦ ⟨scale_pos.le.trans h,fun x n ↦ ?_⟩⟩
  exact (controls.2 x n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ scale_pos.le h 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

public theorem approximation {s : ℝ} (p : 0 ≤ s) :
    s < sectionNorm ↔ ∃ (x : ℕ → ℝ) (n : ℕ),
      s^2 * (∑ i ∈ Finset.range n, (x i)^2) < ∑ j ∈ Finset.range n, output x n j ^ 2 := by
  rw [← not_le,← controls_iff,Controls,and_iff_right p]
  push Not
  rfl

end
end MandelbrotArea.Periods.Resolvent
