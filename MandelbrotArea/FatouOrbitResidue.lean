module

public import MandelbrotArea.FatouOrbitEquation
public import MandelbrotArea.PushInverseBand
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.AbsMax

/-!
# Extracting an isolated pole from the boundary values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

open Pushforward Pushforward.Nearby

/-- The Cauchy integral of a translated, scaled annulus on the outside
has exactly the simple pole of its area concentrated at the center. -/
private lemma annular_formula (p : 0 < r) (q : 4*r < dist x y) :
    (∫ z in localize y r '' Pushforward.band, (z-x)⁻¹) =
      -(((r^2*(7*π):ℝ):ℂ) * (x-y)⁻¹) := by
  have d (z : ℂ) : HasDerivAt (localize y r) (r:ℂ) z := by
    unfold localize
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (r:ℂ)).const_add y
  have f : ∀ z ∈ Pushforward.band, HasFDerivWithinAt (localize y r) (fderiv ℝ (localize y r) z) Pushforward.band z :=
    fun z _ ↦ ((d z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have k : InjOn (localize y r) Pushforward.band := fun _ _ _ _ e ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel e)
  have m : (∫ z in Pushforward.band, (localize y r z-x)⁻¹) = (7*π) • (-(x-y)⁻¹) := by
    have m : (fun z ↦ (localize y r z-x)⁻¹) =
        transform y r 0 (fun z ↦ 1/(z-x)) := by ext z; simp [transform]
    apply band_constant
    · rw [m]
      exact term_continuous p q 1 0
    intro R h
    have a : r*R < dist x y := by linarith [mul_lt_mul_of_pos_left h.2 p]
    rw [m,average_one (by linarith [h.1] : 0 < R) p a 1 0]
    simp [Pushforward.Nearby.test]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume Pushforward.band_measurable f k]
  simp only [Complex.fderiv_det (d _).differentiableAt,abs_sq,(d _).deriv,
    Complex.norm_real,Real.norm_of_nonneg p.le]
  rw [integral_smul,m,smul_smul,Complex.real_smul,mul_neg]

private lemma annular_open (p : 0 < r) (y : ℂ) : IsOpen (localize y r '' Pushforward.band) := by
  have n : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have e : localize y r '' Pushforward.band = (fun z : ℂ ↦ (z-y)/(r:ℂ)) ⁻¹' Pushforward.band := by
    ext z
    constructor
    · rintro ⟨t,h,rfl⟩
      simpa only [mem_preimage,localize,add_sub_cancel_left,mul_div_cancel_left₀ _ n] using h
    · intro h
      refine ⟨(z-y)/(r:ℂ),h,?_⟩
      rw [localize,mul_div_cancel₀ _ n,add_sub_cancel]
  rw [e]
  have t : IsOpen Pushforward.band := isOpen_Ioo.preimage continuous_norm
  exact t.preimage ((continuous_id'.sub continuous_const).div_const _)

private lemma indicated (u : MeasurableSet S) (v : S ⊆ ball (0:ℂ) 4) (x : ℂ) :
    velocity (S.indicator (fun _ ↦ 1)) x = ∫ z in S, (z-x)⁻¹ := by
  have m : (fun z ↦ S.indicator (fun _ ↦ (1:ℂ)) z * (z-x)⁻¹) =
      S.indicator (fun z ↦ (z-x)⁻¹) := by
    ext z
    by_cases h : z ∈ S <;> simp [h]
  rw [velocity,m,setIntegral_indicator u,inter_eq_self_of_subset_right v]

/-- The transform of the transported coefficient has the same boundary
values as a function with a genuine simple pole at a prescribed point
of the component. The returned function is the pole-cleared one. -/
public theorem residue (a : c ∈ M) (u : Repelling c) (o : IsOpen U)
    (b : IsPreconnected U) (s : U ⊆ interior (body c)) (p : y ∈ U) :
    ∃ f H : ℂ → ℂ, Invariant c f 1 ∧ DiffContOnCl ℂ H U ∧ H y ≠ 0 ∧
      ∀ z ∈ frontier U, H z = (z-y)*velocity f z := by
  obtain ⟨δ,v,l⟩ := Metric.isOpen_iff.mp o y p
  let r := δ/8
  have j : 0 < r := by unfold r; positivity
  let T := localize y r '' Pushforward.band
  have t : T ⊆ U := by
    rintro _ ⟨z,h,rfl⟩
    apply l
    rw [mem_ball,localize_dist j]
    linarith [mul_lt_mul_of_pos_left h.2 j,show r = δ/8 from rfl]
  have w := (annular_open j y).measurableSet
  obtain ⟨f,D,P⟩ := transport a u o b s t (annular_open j y)
  let g := T.indicator (fun _ ↦ (1:ℂ))
  let h := fun z ↦ f z - g z
  have gm : Measurable g := measurable_const.indicator w
  have gb (z) : ‖g z‖ ≤ 1 := by
    by_cases v : z ∈ T <;> simp [g,v]
  have d : Measurable h := D.measurable.sub gm
  have r₀ (z) : ‖h z‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (D.bound z) (gb z)).trans (by norm_num))
  have m : DifferentiableOn ℂ (velocity h) U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply velocity_regular d r₀
    filter_upwards [o.mem_nhds hz] with a ha
    exact sub_eq_zero.mpr (P ha)
  have e : ContinuousOn (velocity h) (closure U) := by
    intro z hz
    have z₀ := closure_minimal (s.trans interior_subset) (body_compact a).isClosed hz
    exact (velocity_continuous d r₀ (show ‖z‖ ≤ 2 from z₀ 0)).continuousWithinAt
  let A := ((r^2*(7*π):ℝ):ℂ)
  have n : A ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : r^2*(7*π) ≠ (0:ℝ))
  refine ⟨f,fun z ↦ (z-y)*velocity h z - A,D,⟨?_,?_⟩,by simpa using n,?_⟩
  · exact ((differentiableOn_id.sub_const _).mul m).sub_const _
  · exact ((continuousOn_id.sub continuousOn_const).mul e).sub continuousOn_const
  intro z hz
  have z₀ : z ∉ U := fun q ↦ hz.2 (o.interior_eq.symm ▸ q)
  have z₁ : 4*r < dist z y := by
    have d : δ ≤ dist z y := le_of_not_gt (fun x ↦ z₀ (l (mem_ball.mpr x)))
    unfold r
    linarith
  have z₂ : z-y ≠ 0 := sub_ne_zero.mpr (fun q ↦ z₀ (q.symm ▸ p))
  have q : velocity g z = -(A*(z-y)⁻¹) :=
    (indicated w (fun _ k ↦ body_small (interior_subset (s (t k)))) _).trans (annular_formula j z₁)
  have eq : velocity h z = velocity f z - velocity g z := by
    unfold velocity
    rw [← integral_sub (velocity_integrable D.measurable D.bound z) (velocity_integrable gm gb z)]
    simp only [h,sub_mul]
  dsimp only
  rw [eq,q]
  field_simp
  ring

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
