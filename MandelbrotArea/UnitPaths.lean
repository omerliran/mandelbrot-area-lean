module

public import MandelbrotArea.StripIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Change of variables to the open unit interval
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

@[expose] public def road (a t : ℝ) := a + t/(1-t)
@[expose] public def wall (t : ℝ) := 2*t-1
@[expose] public def weight (t : ℝ) := 1/(1-t)^2

public lemma road_mem (a : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    road a t ∈ Ioi a := lt_add_of_pos_right _ (div_pos h.1 (sub_pos.mpr h.2))

public lemma wall_mem (h : t ∈ Ioo (0:ℝ) 1) : wall t ∈ Ioo (-1:ℝ) 1 := by
  unfold wall
  constructor <;> linarith [h.1,h.2]

public lemma road_cover (a : ℝ) : road a '' Ioo 0 1 = Ioi a := by
  apply Set.Subset.antisymm
  · exact image_subset_iff.mpr (fun _ h ↦ road_mem _ h)
  intro x h
  have p := sub_pos.mpr (mem_Ioi.mp h)
  have l : 0 < 1+(x-a) := by linarith
  refine ⟨(x-a)/(1+(x-a)),⟨div_pos p l,(div_lt_one l).mpr (by linarith)⟩,?_⟩
  rw [road,show 1-(x-a)/(1+(x-a)) = 1/(1+(x-a)) by field_simp; ring]
  field_simp
  ring

public lemma wall_cover : wall '' Ioo 0 1 = Ioo (-1) 1 := by
  apply Set.Subset.antisymm
  · exact image_subset_iff.mpr (fun _ h ↦ wall_mem h)
  intro x h
  refine ⟨(x+1)/2,⟨by linarith [h.1],by linarith [h.2]⟩,?_⟩
  unfold wall
  ring

public lemma road_mono (a : ℝ) : MonotoneOn (road a) (Ioo 0 1) := by
  intro x hx y hy u
  exact add_le_add le_rfl ((div_le_div_iff₀ (sub_pos.mpr hx.2)
    (sub_pos.mpr hy.2)).mpr (by linarith))

public lemma wall_mono : MonotoneOn wall (Ioo 0 1) := by
  intro x _ y _ h
  unfold wall
  linarith

public lemma road_deriv (a : ℝ) (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (road a) (weight t) (Ioo 0 1) t := by
  have q := ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub (1:ℝ))
    (sub_pos.mpr h.2).ne').const_add a
  rw [show 1*(1-t)-t*(-1) = 1 by ring] at q
  exact q.hasDerivWithinAt

public lemma wall_deriv (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt wall 2 (Ioo 0 1) t := by
  have q := ((hasDerivAt_id' t).const_mul (2:ℝ)).sub_const 1
  rw [mul_one] at q
  exact q.hasDerivWithinAt

public lemma road_change (a : ℝ) {φ : ℝ → ℂ} (p : IntegrableOn φ (Ioi a)) :
    IntegrableOn (fun t ↦ weight t • φ (road a t)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, weight t • φ (road a t)) = (∫ x in Ioi a, φ x) := by
  rw [← road_cover] at p ⊢
  exact ⟨(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (road_deriv _) (road_mono _) φ).mp p,
    (integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (road_deriv _) (road_mono _) φ).symm⟩

public lemma wall_change {φ : ℝ → ℂ} (p : IntervalIntegrable φ volume (-1) 1) :
    IntegrableOn (fun t ↦ (2:ℝ) • φ (wall t)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, (2:ℝ) • φ (wall t)) = (∫ x in (-1:ℝ)..1, φ x) := by
  have q : IntegrableOn φ (Ioo (-1) 1) := p.1.mono_set Ioo_subset_Ioc_self
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo,← wall_cover]
  rw [← wall_cover] at q
  exact ⟨(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (f':=fun _ ↦ 2) wall_deriv wall_mono φ).mp q,
    (integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (f':=fun _ ↦ 2) wall_deriv wall_mono φ).symm⟩

end
end MandelbrotArea.AnalyticSum
