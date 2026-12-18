module

public import MandelbrotArea.SilentAlgebra
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Resolvents obtained from a finite escape

One iterate separates the escaping point from every member of
the bounded sequence. A geometric series and polynomial divided
differences give the reciprocal multiplier.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

namespace Good

public lemma geometric (h : Good x f) (l : ∀ i, ‖f i‖ ≤ 2/3) :
    Good x (fun i ↦ (1-f i)⁻¹) := by
  let a := fun (n i : ℕ) ↦ ∑ j ∈ Finset.range n, f i ^ j
  have u (n : ℕ) : Good x (a n) := by
    induction n with
    | zero => simpa [a] using const x 0
    | succ n ih =>
      simpa only [a,Finset.sum_range_succ] using ih.add (h.pow n)
  refine limit (C := 3) u (fun i ↦ (hasSum_geometric_of_norm_lt_one
    ((l i).trans_lt (by norm_num))).tendsto_sum_nat) ?_
  intro n i
  have s := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦ (2/3:ℝ)^j)
    (fun j _ ↦ ?_)).trans ?_)
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (l i) _
  · exact (s.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
      (by rw [s.tsum_eq]; norm_num)

public lemma iterate (x : ℕ → ℂ) (c : ℂ) (n : ℕ) :
    Good x (fun i ↦ (quad c)^[n] (x i)) := by
  induction n with
  | zero => exact coord _
  | succ n ih =>
    simpa only [iterate_succ_apply',quad] using (ih.pow 2).add (const x c)

public lemma divided (a : Inside c x) (e : Esc c z) (n : ℕ) :
    Good x (fun i ↦ ((quad c)^[n] (x i) - (quad c)^[n] z)/(x i-z)) := by
  induction n with
  | zero =>
    have t (i : ℕ) : x i-z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (a.ne e i)).symm
    simpa only [iterate_zero_apply,div_self (t _)] using const x 1
  | succ n ih =>
    have t := ih.mul ((iterate x c n).add (const x ((quad c)^[n] z)))
    convert t using 1
    ext1 i
    simp only [iterate_succ_apply',quad]
    ring

public lemma inverse (a : Inside c x) (e : Esc c z) :
    Good x (fun i ↦ (x i - z)⁻¹) := by
  obtain ⟨k,l⟩ := id e
  let A := (quad c)^[k] z
  have v : 3 ≤ ‖A‖ := l
  have p : 0 < ‖A‖ := by linarith
  have r : A ≠ 0 := norm_pos_iff.mp p
  have h := (iterate x c k).mul (const x A⁻¹)
  have m (i : ℕ) : ‖(quad c)^[k] (x i)*A⁻¹‖ ≤ 2/3 := by
    rw [norm_mul,norm_inv,← div_eq_mul_inv]
    rw [div_le_div_iff₀ p (by norm_num)]
    linarith [a i k]
  have t := ((divided a e k).mul (h.geometric m)).mul (const x (-A⁻¹))
  convert t using 1
  ext1 i
  have u : (quad c)^[k] (x i)-A ≠ 0 := sub_ne_zero.mpr (fun j ↦ by
    have g := a i k; rw [j] at g; linarith)
  change (x i-z)⁻¹ = ((quad c)^[k] (x i)-A)/(x i-z) *
    (1-(quad c)^[k] (x i)*A⁻¹)⁻¹ * -A⁻¹
  rw [show 1 - (quad c)^[k] (x i)*A⁻¹ = -((quad c)^[k] (x i)-A)/A by field_simp; ring]
  have s := sub_ne_zero.mpr (sub_ne_zero.mp (a.ne e i)).symm
  field_simp

end Good

end
end MandelbrotArea.Periods.SummableOrbit
