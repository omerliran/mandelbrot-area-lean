module

public import MandelbrotArea.Interior
public import MandelbrotArea.Cycles
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Ray.Misc.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The period-three part of the endpoint

For a cycle (z,w,v), put a=z+w+v. The parameter and multiplier
are quadratic and cubic polynomials in a. This removes the iterate
conditions from the integral over all period-three components.

The cycle equations are the classical period-three equations, e.g.
W. Jung, Some Explicit Formulas for the Iteration of Rational Functions,
Section 2. All algebraic and dynamical implications are checked below.
-/

open Set Function Polynomial MeasureTheory
open scoped Real Topology

namespace MandelbrotArea.Three

noncomputable section

@[expose] public def param (a : ℂ) := -a^2 - a - 2
@[expose] public def mult (a : ℂ) := 8 * ((a+1) * param a + 1)
@[expose] public def domain := {a : ℂ | ‖mult a‖ < 1}
@[expose] public def region := param '' domain

@[expose] public def trace (c z : ℂ) := z + quad c z + quad c (quad c z)

private lemma root (a c : ℂ) :
    ∃ z : ℂ, z^3 - a*z^2 + (c-a-1)*z - ((a+1)*c+1) = 0 := by
  let P : ℂ[X] := X^3 - C a * X^2 + C (c-a-1) * X - C ((a+1)*c+1)
  have ne : P.degree ≠ 0 := by
    intro hz
    have e := congrArg (fun p : ℂ[X] ↦ p.coeff 3) (eq_C_of_degree_eq_zero hz)
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul, coeff_C,
      coeff_X_pow, coeff_X] at e
    norm_num at e
  obtain ⟨z, h⟩ := IsAlgClosed.exists_root P ne
  exact ⟨z, by simpa [P, IsRoot.def] using h⟩

public lemma deriv_three (c z : ℂ) :
    HasDerivAt ((quad c)^[3]) (8 * (z * quad c z * quad c (quad c z))) z := by
  change HasDerivAt (quad c ∘ (quad c ∘ quad c)) _ _
  refine ((quad_deriv c ((quad c ∘ quad c) z)).comp z
    ((quad_deriv c (quad c z)).comp z (quad_deriv c z))).congr_deriv ?_
  simp only [comp_apply]
  ring

public lemma cycle (a : ℂ) :
    ∃ z : ℂ, (quad (param a))^[3] z = z ∧ trace (param a) z = a ∧
      8 * (z * quad (param a) z * quad (param a) (quad (param a) z)) = mult a := by
  obtain ⟨z, h⟩ := root a (param a)
  let w := quad (param a) z
  let v := a-z-w
  have hw : quad (param a) w = v := by
    unfold v w quad param
    unfold param at h
    linear_combination (z+a)*h
  have hv : quad (param a) v = z := by
    unfold v w quad param
    unfold param at h
    linear_combination (z+a+2)*h
  refine ⟨z, ?_, ?_, ?_⟩
  · change quad (param a) (quad (param a) w) = z
    rw [hw, hv]
  · change z+w+quad (param a) w = a
    rw [hw]
    unfold v
    ring
  · change 8*(z*w*quad (param a) w) = mult a
    rw [hw]
    unfold v w quad mult param
    unfold param at h
    linear_combination 8*(-z^2-(a+1)*z+1)*h

public theorem exists_attracting {a : ℂ} (ha : a ∈ domain) :
    ∃ z, Attracts (param a) z 3 ∧ quad (param a) z ≠ z ∧ trace (param a) z = a := by
  obtain ⟨z, e, t, prod⟩ := cycle a
  refine ⟨z, ⟨by decide, e, mult a, prod ▸ deriv_three _ _, ha⟩, ?_, t⟩
  intro fixed
  rw [trace, fixed, fixed] at t
  have ep : 8*z^2 + 4*z + 2 = 0 := by
    unfold quad param at fixed
    rw [← t] at fixed
    linear_combination -fixed
  have one : mult a = 1 := by
    rw [← prod, fixed, fixed]
    linear_combination (z-1/2)*ep
  change ‖mult a‖ < 1 at ha
  simp [one] at ha

private lemma same_trace {c z y : ℂ} (h : Attracts c z 3) (hy : Attracts c y 3) :
    trace c z = trace c y := by
  obtain ⟨i, hi, rfl⟩ := h.same_orbit hy
  have e : quad c (quad c (quad c z)) = z := h.fix
  interval_cases i
  · rfl
  · change _ = trace c (quad c z)
    rw [trace, trace, e]
    ring
  · change _ = trace c (quad c (quad c z))
    rw [trace, trace, e]
    ring

public theorem inj : InjOn param domain := by
  intro a ha b hb e
  obtain ⟨z, hz, _, tz⟩ := exists_attracting ha
  obtain ⟨y, hy, _, ty⟩ := exists_attracting hb
  rw [e] at hz tz
  exact tz.symm.trans ((same_trace hz hy).trans ty)

/-- Recover the multiplier parametrization from a genuine cycle. -/
private lemma recover (c z w v : ℂ) (h : z^2+c=w) (g : w^2+c=v) (k : v^2+c=z)
    (ne : w ≠ z) :
    param (z+w+v) = c ∧ mult (z+w+v) = 8*(z*w*v) := by
  have s : z*w+w*v+v*z+(z+w+v)+1-c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
    rw [mul_zero]
    linear_combination (w+v+1)*h - (z+v)*g - k
  have t : param (z+w+v) = c := by
    unfold param
    linear_combination -h - g - k - 2*s
  refine ⟨t, ?_⟩
  rw [mult, t]
  linear_combination 8*((w+v+1)*h + g + (1-z)*s)

public theorem mem_iff (c : ℂ) :
    c ∈ region ↔ ∃ z, Attracts c z 3 ∧ quad c z ≠ z := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, hz, ne, _⟩ := exists_attracting ha
    exact ⟨z, hz, ne⟩
  · rintro ⟨z, hz, ne⟩
    obtain ⟨e, h⟩ := recover c z (quad c z) (quad c (quad c z)) rfl rfl hz.fix ne
    obtain ⟨μ, hd, hμ⟩ := hz.derivative
    refine ⟨trace c z, ?_, e⟩
    change ‖mult (z + quad c z + quad c (quad c z))‖ < 1
    rwa [h, (deriv_three c z).unique hd]

public theorem subset : region ⊆ M := by
  intro c hc
  obtain ⟨z, hz, _⟩ := (mem_iff c).mp hc
  exact hz.mem

public theorem disjoint_core : Disjoint region Interior.core := by
  refine Set.disjoint_left.mpr fun c h hc ↦ ?_
  obtain ⟨z, hz, ne⟩ := (mem_iff c).mp h
  rcases hc with hc | hc
  · obtain ⟨p, hp⟩ := Interior.cardioid_attracts hc
    exact ne (hp.fixes hz)
  · obtain ⟨p, hp⟩ := Interior.bulb_attracts hc
    have h2 := hp.fixes hz
    have h3 := hz.fix
    change quad c ((quad c)^[2] z) = z at h3
    rw [h2] at h3
    exact ne h3

public theorem region_subset : region ⊆ Interior.rest :=
  fun _ h ↦ ⟨subset h, Set.disjoint_left.mp disjoint_core h⟩

public lemma param_deriv (z : ℂ) : HasDerivAt param (-(2*z+1)) z := by
  refine (((hasDerivAt_pow 2 z).neg.fun_sub (hasDerivAt_id' z)).sub_const 2).congr_deriv ?_
  push_cast
  ring

public lemma measurable_domain : MeasurableSet domain := by
  apply (isOpen_lt _ continuous_const).measurableSet
  unfold mult param
  fun_prop

public lemma measurable_region : MeasurableSet region :=
  measurable_domain.image_of_continuousOn_injOn
    (fun z _ ↦ (param_deriv z).continuousAt.continuousWithinAt) inj

/-- An ordinary algebraic integral for the contribution of all
period-three components. There are no orbit tests in the integral. -/
public theorem area :
    volume.real region = ∫ z in domain, ‖2*z+1‖^2 := by
  have h : (∫ _ : ℂ in param '' domain, (1 : ℝ)) = volume.real region := by
    simp [region]
  have hd (z : ℂ) (_ : z ∈ domain) :
      HasFDerivWithinAt param (fderiv ℝ param z) domain z :=
    ((param_deriv z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← h, integral_image_eq_integral_abs_det_fderiv_smul volume measurable_domain hd inj]
  apply setIntegral_congr_fun measurable_domain
  intro z _
  dsimp only
  rw [Complex.fderiv_det (param_deriv z).differentiableAt, (param_deriv z).deriv,
    norm_neg, abs_sq, smul_eq_mul, mul_one]

/-- The part left after all components of periods one, two and three.
This set still contains any boundary contribution. -/
@[expose] public def remaining := Interior.rest \ region

public theorem F_one :
    F 1 = 9/16 - ((∫ z in domain, ‖2*z+1‖^2) + volume.real remaining) / π := by
  rw [Interior.F_one, remaining, measureReal_sdiff region_subset measurable_region
    (measure_ne_top_of_subset sdiff_subset Interior.finite_M), ← area, add_sub_cancel]

end
end MandelbrotArea.Three
