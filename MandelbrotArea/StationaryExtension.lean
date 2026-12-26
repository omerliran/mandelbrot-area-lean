module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Ray.Analytic.Analytic

/-!
# Entire extensions from the marked principal parts

At each mark, the specified simple-pole coefficient cancels the
linear term of the product with the squared vector field. Its
derivative is therefore divisible by the vector field there.
Off the marks the product rule supplies this divisibility directly,
even at any further zeros of the vector field.
-/

open Set Filter
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

variable {E : Set ℂ} {v q T S f : ℂ → ℂ} {a d : ℂ}

private lemma slope_second (av : AnalyticAt ℂ v a) :
    deriv (dslope v a) a = deriv (deriv v) a / 2 := by
  obtain ⟨p,h⟩ := av
  simp [h.has_fpower_series_dslope_fslope.deriv, FormalMultilinearSeries.fslope,
    h.coeff_eq_iteratedDeriv_div, iteratedDeriv_eq_iterate]

/-- The constant term is fixed by the double pole. The linear contribution
of the simple pole cancels the one from the squared slope. -/
private lemma mark_derivative (av : AnalyticAt ℂ v a) (va : v a = 0) (dv : deriv v a = 1)
    (af : AnalyticAt ℂ f a) (ta : T a = d)
    (prod : ∀ᶠ z in 𝓝[≠] a, T z = v z ^ 2 * q z)
    (part : ∀ᶠ z in 𝓝[≠] a,
      q z = f z + d / (z-a)^2 + (-deriv (deriv v) a*d) / (z-a)) :
    HasDerivAt T 0 a := by
  have e : T =ᶠ[𝓝 a] fun z ↦ dslope v a z ^ 2 *
      ((z-a)^2 * f z + d + (-deriv (deriv v) a*d) * (z-a)) := by
    filter_upwards [eventually_nhdsWithin_iff.mp (prod.and part)] with z hz
    by_cases h : z = a
    · subst z
      simp [ta, dv]
    obtain ⟨t,u⟩ := hz h
    rw [t,u,dslope_of_ne _ h,slope_def_field,va,sub_zero]
    have n := sub_ne_zero.mpr h
    field_simp
  have y := (hasDerivAt_id' a).sub_const a
  have s := (av.dslope (c := a)).differentiableAt.hasDerivAt
  have j := (s.fun_pow 2).fun_mul
    ((((y.fun_pow 2).fun_mul af.differentiableAt.hasDerivAt).add_const d).fun_add
      (y.const_mul (-deriv (deriv v) a*d)))
  have k := j.congr_of_eventuallyEq e
  rw [slope_second av, dslope_same, dv] at k
  convert k using 1
  ring

/-- A quotient across a simple zero extends as the ratio of the slopes.
The product identity holds globally, so no further division is needed. -/
private lemma mark_quotient (av : AnalyticAt ℂ v a) (va : v a = 0) (dv : deriv v a = 1)
    (at' : AnalyticAt ℂ T a) (prod : ∀ z, deriv T z = v z * S z)
    (sa : S a = deriv (deriv T) a) : AnalyticAt ℂ S a := by
  have n : dslope v a a ≠ 0 := by rw [dslope_same,dv]; exact one_ne_zero
  have u := av.dslope (c := a)
  refine ((at'.deriv.dslope (c := a)).fun_div u n).congr ?_
  filter_upwards [u.continuousAt.eventually_ne n] with z nz
  by_cases h : z = a
  · subst z
    simp [sa,dv]
  apply (div_eq_iff nz).mpr
  rw [dslope_of_ne _ h,dslope_of_ne _ h,slope_def_field,slope_def_field,
    prod z, prod a,va,zero_mul,sub_zero,sub_zero]
  ring

/-- Multiplication by the squared vector field removes the marked poles.
The prescribed principal parts also make the derivative of this extension
a multiple of the vector field, with an entire factor. -/
public theorem extension (closed : IsClosed E) (disc : IsDiscrete E)
    (av : Differentiable ℂ v) (an : AnalyticOnNhd ℂ q Eᶜ)
    (marks : ∀ a ∈ E, v a = 0 ∧ deriv v a = 1)
    (parts : ∀ a ∈ E, ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧
      ∀ᶠ z in 𝓝[≠] a, q z = f z + d / (z-a)^2 + (-deriv (deriv v) a*d) / (z-a)) :
    ∃ T S : ℂ → ℂ, Differentiable ℂ T ∧ Differentiable ℂ S ∧
      (∀ x, deriv T x = v x * S x) ∧ (∀ a ∈ E, T a = d) ∧
      (∀ z ∈ Eᶜ, T z = v z ^ 2 * q z ∧ S z = 2 * deriv v z * q z + v z * deriv q z) := by
  classical
  let T := E.piecewise (fun _ ↦ d) (fun z ↦ v z ^ 2 * q z)
  let S := E.piecewise (deriv (deriv T)) (fun z ↦ 2 * deriv v z * q z + v z * deriv q z)
  have ta (a) (m : a ∈ E) : T a = d := E.piecewise_eq_of_mem _ _ m
  have away (z) (m : z ∈ Eᶜ) :
      T z = v z ^ 2 * q z ∧ S z = 2 * deriv v z * q z + v z * deriv q z :=
    ⟨E.piecewise_eq_of_notMem _ _ m, E.piecewise_eq_of_notMem _ _ m⟩
  have dt (z) : HasDerivAt T (v z * S z) z := by
    by_cases m : z ∈ E
    · obtain ⟨f,af,part⟩ := parts z m
      obtain ⟨vz,dv⟩ := marks z m
      rw [vz, zero_mul]
      refine mark_derivative (av.analyticAt z) vz dv af (ta z m) ?_ part
      have u : Eᶜ ∈ 𝓝[≠] z := disjoint_principal_right.mp
        (isClosed_and_discrete_iff.mp ⟨closed,disc⟩ z)
      exact eventually_of_mem u fun x hx ↦ (away x hx).1
    have g := ((av z).hasDerivAt.fun_pow 2).fun_mul (an z m).differentiableAt.hasDerivAt
    have u : T =ᶠ[𝓝 z] (fun x ↦ v x ^ 2 * q x) :=
      eventually_of_mem (closed.isOpen_compl.mem_nhds m) fun x hx ↦ (away x hx).1
    convert g.congr_of_eventuallyEq u using 1
    rw [(away z m).2]
    ring
  have at' : Differentiable ℂ T := fun z ↦ (dt z).differentiableAt
  have prod : ∀ z, deriv T z = v z * S z := fun z ↦ (dt z).deriv
  refine ⟨T, S, at', ?_, prod, ta, away⟩
  intro z
  by_cases m : z ∈ E
  · obtain ⟨vz,dv⟩ := marks z m
    exact (mark_quotient (av.analyticAt z) vz dv (at'.analyticAt z) prod
      (E.piecewise_eq_of_mem _ _ m)).differentiableAt
  have b := av.analyticAt z
  have c := an z m
  have r : AnalyticAt ℂ (fun x ↦ 2 * deriv v x * q x + v x * deriv q x) z :=
    ((analyticAt_const.fun_mul b.deriv).fun_mul c).fun_add (b.fun_mul c.deriv)
  exact r.differentiableAt.congr_of_eventuallyEq
    (eventually_of_mem (closed.isOpen_compl.mem_nhds m) fun x hx ↦ (away x hx).2)

end MandelbrotArea.Periods.Stationary
