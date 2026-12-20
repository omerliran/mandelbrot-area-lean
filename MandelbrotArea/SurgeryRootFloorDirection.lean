module

public import MandelbrotArea.SurgeryRootFloorActual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# An inverse step retaining a complex linear term
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

variable {g X Y : ℂ} {E T : ℝ} {F : ℂ → ℂ}

public lemma direction (e : x ≠ y) (T₀ : Set ℂ) (m : T₀ ∈ 𝓝 x) :
    ∃ z ∈ T₀, z ≠ x ∧ dist z x + dist z y = dist x y := by
  obtain ⟨s,p,h⟩ := Metric.mem_nhds_iff.mp m
  have D := dist_pos.mpr e
  let j := min (s/2) (dist x y)
  have j₀ : 0 < j := lt_min (half_pos p) D
  have j₁ : j ≤ dist x y := min_le_right _ _
  obtain ⟨z,a,b⟩ := exists_dist_eq x y (sub_nonneg.mpr ((div_le_one D).mpr j₁))
    (div_pos j₀ D).le (sub_add_cancel _ _)
  rw [div_mul_cancel₀ _ D.ne',dist_comm] at a
  rw [sub_mul,div_mul_cancel₀ _ D.ne',one_mul] at b
  exact ⟨z,h (mem_ball.mpr (a.trans_lt ((min_le_left _ _).trans_lt (half_lt_self p)))),
    dist_pos.mp (j₀.trans_eq a.symm),by linarith only [a,b]⟩

public lemma little (h : HasDerivAt F g x) (t : ‖g‖ < B) :
    ∀ᶠ z in 𝓝 x, z ≠ x → dist (F z) (F x) < B*dist z x := by
  have a := h.tendsto_slope.norm.eventually_lt_const t
  rw [eventually_nhdsWithin_iff] at a
  filter_upwards [a] with z m e
  have u := m (show z ∈ ({x} : Set ℂ)ᶜ from e)
  rwa [slope_def_field,norm_div,← dist_eq_norm,← dist_eq_norm,div_lt_iff₀ (dist_pos.mpr e)] at u

/-- A local inverse controls both the length and the error after
subtracting a chosen complex linear term. -/
public lemma toward (h : AnalyticAt ℂ F x) (p : deriv F x ≠ 0)
    (t : ‖(deriv F x)⁻¹‖ < B) (u : ‖(deriv F x)⁻¹-g‖ < E)
    (v : x ∈ ball c R) (l : F x ≠ y) :
    ∃ z ∈ ball c R, dist (F z) (F x) + dist (F z) y = dist (F x) y ∧
      dist z x < B*dist (F z) (F x) ∧ dist (z-g*F z) (x-g*F x) < E*dist (F z) (F x) := by
  have G : ∃ f : ℂ → ℂ, HasDerivAt f (deriv F x)⁻¹ (F x) ∧ f (F x) = x ∧
      ∀ᶠ b in 𝓝 (F x), F (f b) = b :=
    ⟨_,(h.hasStrictDerivAt.to_localInverse p).hasDerivAt,
      (h.hasStrictDerivAt.eventually_left_inverse p).self_of_nhds,
      h.hasStrictDerivAt.eventually_right_inverse p⟩
  obtain ⟨f,d,X,D⟩ := G
  have A : HasDerivAt (fun w ↦ f w-g*w) ((deriv F x)⁻¹-g) (F x) := by
    simpa only [mul_one,Pi.sub_def] using d.sub ((hasDerivAt_id' (F x)).const_mul g)
  have J := d.continuousAt.tendsto
  rw [X] at J
  have U : ∀ᶠ w in 𝓝 (F x), F (f w) = w ∧ f w ∈ ball c R ∧
      (w ≠ F x → dist (f w) (f (F x)) < B*dist w (F x)) ∧
      (w ≠ F x → dist (f w-g*w) (f (F x)-g*F x) < E*dist w (F x)) :=
    D.and ((J.eventually (isOpen_ball.eventually_mem v)).and ((little d t).and (little A u)))
  obtain ⟨w,⟨Q,M,N,P⟩,b,a⟩ := direction l _ U
  refine ⟨f w,M,?_,?_,?_⟩
  · rwa [Q]
  · rw [Q]
    simpa only [X] using N b
  · rw [Q]
    simpa only [X] using P b

end
end MandelbrotArea.Periods.Surgery.RootFloor
