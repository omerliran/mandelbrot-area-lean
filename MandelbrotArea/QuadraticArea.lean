module

public import MandelbrotArea.PhaseDisks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Area of a compact forward invariant set

Squaring is injective on each of two half planes with assigned
boundary rays. The two Jacobian integrals therefore sum to at
most twice the area of any compact forward invariant set.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open MeasureTheory
namespace QuadraticArea

@[expose] public def side : Set ℂ := {z | 0 < z.re} ∪ ({z | z.re = 0} ∩ {z | 0 ≤ z.im})

public lemma split_measurable : MeasurableSet side :=
  (measurableSet_lt measurable_const Complex.continuous_re.measurable).union
    ((measurableSet_eq_fun Complex.continuous_re.measurable measurable_const).inter
      (measurableSet_le measurable_const Complex.continuous_im.measurable))

public lemma split_inj (a : quad c z = quad c w) (h : z ∈ side ↔ w ∈ side) : z = w := by
  obtain t | t := sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel a : z^2 = w^2)
  · exact t
  subst z
  simp only [side,mem_union,mem_ofPred_eq,mem_inter_iff,Complex.neg_re,Complex.neg_im] at h
  have b : w.re = 0 := by
    rcases lt_trichotomy w.re 0 with l|l|l
    · exact ((h.mp (.inl (by linarith))).elim l.asymm fun e ↦ l.ne e.1).elim
    · exact l
    · rcases h.mpr (.inl l) with t|t
      · linarith
      · linarith [t.1]
  have d : w.im = 0 := by
    simp only [b,neg_zero,lt_self_iff_false,false_or,true_and] at h
    by_cases m : 0 ≤ w.im
    · linarith [h.mpr m]
    · exact (m (h.mp (by linarith))).elim
  exact Complex.ext (by simp [b]) (by simp [d])

private lemma sheet (m : MeasurableSet U) (i : InjOn (quad c) U) :
    (∫ z in U, 4 * ‖z‖^2) = volume.real (quad c '' U) := by
  have ie : (∫ _ in quad c '' U, (1 : ℝ)) = volume.real (quad c '' U) := by
    simp
  have gd : ∀ z ∈ U, HasFDerivWithinAt (quad c) (fderiv ℝ (quad c) z) U z :=
    fun z _ ↦ ((quad_deriv c z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← ie,integral_image_eq_integral_abs_det_fderiv_smul volume m gd i]
  apply setIntegral_congr_fun m
  intro z _
  simp only [Complex.fderiv_det (quad_deriv c z).differentiableAt,abs_sq,smul_eq_mul,mul_one,
    (quad_deriv c z).deriv,norm_mul,Complex.norm_ofNat]
  ring

public lemma moment (t : IsCompact U) (h : MapsTo (quad c) U U) :
    (∫ z in U, 4 * ‖z‖^2) ≤ 2 * volume.real U := by
  have a : IntegrableOn (fun z : ℂ ↦ 4*‖z‖^2) U :=
    (show Continuous (fun z : ℂ ↦ 4*‖z‖^2) by fun_prop).continuousOn.integrableOn_compact t
  have s {V : Set ℂ} (m : MeasurableSet V) (sub : V ⊆ U)
      (b : ∀ z ∈ V, ∀ w ∈ V, z ∈ side ↔ w ∈ side) :
      (∫ z in V, 4 * ‖z‖^2) ≤ volume.real U := by
    rw [sheet (c := c) m fun _ u _ v e ↦ split_inj e (b _ u _ v)]
    exact measureReal_mono (fun _ ⟨_,l,r⟩ ↦ r ▸ h (sub l)) t.measure_lt_top.ne
  have m := t.measurableSet.diff split_measurable
  have l := s (t.measurableSet.inter split_measurable) inter_subset_left
    fun _ u _ v ↦ iff_of_true u.2 v.2
  have r := s m sdiff_subset fun _ u _ v ↦ iff_of_false u.2 v.2
  have eq := setIntegral_union (disjoint_sdiff_right.mono_left inter_subset_right)
    m (a.mono_set (inter_subset_left (t := side))) (a.mono_set sdiff_subset)
  rw [inter_union_sdiff] at eq
  rw [eq,two_mul]
  exact add_le_add l r

end QuadraticArea

end
end MandelbrotArea.Periods.ReturnJet
