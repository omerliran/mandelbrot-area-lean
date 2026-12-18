module

public import MandelbrotArea.DistortionFamily
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Integrated distortion implies the Mandelbrot coverage inequality
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {V : ↑components}

public lemma Chart.witness (q : Chart c V r M) (hr : 0 < r) (hr' : r ≤ 1)
    (e : rate r * M ≤ B) :
    Witness c (central V).val V.val B := by
  obtain ⟨h,κ,w,z,x,u,t⟩ := q
  exact ⟨r,h,κ,hr,hr',w,z,x,u,(mul_le_mul_of_nonneg_left t (rate_pos hr).le).trans e⟩

private lemma finite (V : ↑components) : volume V.val ≠ ∞ :=
  measure_ne_top_of_subset (component_sub V) Interior.finite_M

public theorem Chart.area (q : Chart c V r M) (hr : 0 < r) (hr' : r ≤ 1) :
    dist c (central V).val^2 * π ≤ Real.exp (rate r * M) * volume.real V.val :=
  (q.witness hr hr' le_rfl).area (finite V)

/-- Arbitrarily many charts with bounded cost at a fixed inner radius
give the exact finite-set test in `Ample`. -/
public theorem uniform (hr : 0 < r) (hr' : r ≤ 1) (q : {V | Chart c V r M}.Infinite) :
    Ample c := by
  refine ⟨Real.exp (rate r * M),Real.exp_pos _,Eventually.of_forall ?_⟩
  apply infinite_coverage (centres := fun V ↦ (central V).val) finite
  exact q.mono fun _ e ↦ Chart.witness e hr hr' le_rfl

/-- The locations, costs and inner radii may be chosen afresh at each n.
The only quantitative condition is a unit logarithmic coefficient after
rescaling the cost by `rate`. -/
public theorem adaptive (q : ∀ᶠ n : ℕ in atTop, ∃ s : Finset ↑components, s.card = n ∧
    ∀ V ∈ s, ∃ r M, 0 < r ∧ r ≤ 1 ∧ Chart c V r M ∧ rate r * M ≤ B + Real.log n) :
    Ample c := by
  refine ⟨Real.exp B,Real.exp_pos _,?_⟩
  filter_upwards [q,eventually_gt_atTop 0] with n a p
  obtain ⟨s,k,t⟩ := a
  refine ⟨s,k,fun V m ↦ ?_⟩
  obtain ⟨r,M,h,u,z,w⟩ := t V m
  have b := (z.witness h u w).area (finite V)
  rwa [Real.exp_add,Real.exp_log (by exact_mod_cast p : 0 < (n:ℝ))] at b

public theorem logarithmic (v : ℕ → ↑components) (inj : Injective v)
    (q : ∀ j, ∃ r M, 0 < r ∧ r ≤ 1 ∧ Chart c (v j) r M ∧
      rate r * M ≤ B + Real.log ((j:ℝ)+1)) :
    Ample c := by
  refine ⟨Real.exp B,Real.exp_pos _,Eventually.of_forall ?_⟩
  refine family_coverage (centres := fun V ↦ (central V).val) finite v inj ?_
  intro j
  obtain ⟨r,M,h,u,z,w⟩ := q j
  exact z.witness h u w

public theorem uniform_null :
    volume {c : ℂ | c ∈ MandelbrotArea.M ∧ ∃ r M, 0 < r ∧ r ≤ 1 ∧ {V | Chart c V r M}.Infinite} = 0 := by
  refine measure_mono_null ?_ ample_null
  rintro c ⟨hc,r,M,p,u,h⟩
  exact ⟨hc,uniform p u h⟩

end
end MandelbrotArea.Periods.Distortion
