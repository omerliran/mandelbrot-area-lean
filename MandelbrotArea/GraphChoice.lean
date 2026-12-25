module

public import MandelbrotArea.GraphVertical
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Analyticity of a continuous selection at multiple roots
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Perturbation

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- Isolation of a fiber, uniform in the first coordinate, at any
center with a nonzero vertical derivative of finite order. -/
public lemma vertical_ball (a₀ : AnalyticAt ℂ P (x,y)) (p : jet m P (x,y) ≠ 0) :
    ∃ r > 0, ∀ᶠ z in 𝓝 x, ∀ v ∈ ball y r, ∀ w ∈ ball y r,
      (∀ i < m, jet i P (z,v) = 0) → P (z,w) = 0 → v = w := by
  let a := jet m P (x,y)
  have h : ∀ᶠ t in 𝓝 (x,y), 0 < (jet m P t / a).re := by
    have s : ContinuousAt (fun t ↦ (jet m P t / a).re) (x,y) :=
      Complex.continuous_re.continuousAt.comp ((jet_analytic a₀ m).continuousAt.div_const _)
    exact s.eventually (lt_mem_nhds (by simp [a,div_self p] : 0 < (jet m P (x,y)/a).re))
  obtain ⟨A,b,D,d,e⟩ := mem_nhds_prod_iff.mp (a₀.eventually_analyticAt.and h)
  obtain ⟨r,g,k⟩ := Metric.mem_nhds_iff.mp d
  refine ⟨r,g,?_⟩
  filter_upwards [b] with z l
  intro v j w n
  exact vertical_unique _ (convex_ball _ _) j n
    (fun t u ↦ (e (show (z,t) ∈ A ×ˢ D from ⟨l,k u⟩)).1)
    (a:=a) (fun t u ↦ (e (show (z,t) ∈ A ×ˢ D from ⟨l,k u⟩)).2)

/-- When both graphs pass through the center, the isolation
neighborhood contains them both for all nearby parameters. -/
private lemma vertical_pair (a₀ : AnalyticAt ℂ P (x,f x)) (p : jet m P (x,f x) ≠ 0)
    (d : ContinuousAt f x) (e : ContinuousAt g x) (l : g x = f x) :
    ∀ᶠ z in 𝓝 x, (∀ i < m, jet i P (z,g z) = 0) → P (z,f z) = 0 → g z = f z := by
  obtain ⟨r,b,h⟩ := vertical_ball a₀ p
  have u : ball (f x) r ∈ 𝓝 (g x) := by rw [l]; exact ball_mem_nhds _ b
  filter_upwards [h,e u,d (ball_mem_nhds _ b)] with z m v w
  exact m _ v _ w

/-- The top vanishing derivative has a simple root. Locally the
points of full multiplicity agree with this implicit branch. If they
accumulate then every lower jet on that branch vanishes identically. -/
private lemma full_order (a₀ : AnalyticAt ℂ P (x,f x)) (p : jet (m+1) P (x,f x) ≠ 0)
    (v : jet m P (x,f x) = 0) (d : ContinuousAt f x)
    (e : ∀ᶠ z in 𝓝 x, P (z,f z) = 0)
    (l : ∃ᶠ z in 𝓝[≠] x, ∀ i < m+1, jet i P (z,f z) = 0) :
    AnalyticAt ℂ f x := by
  obtain ⟨g,h,b,u⟩ := implicit_zero (jet_analytic a₀ m) v (by rwa [← jet_succ])
  have n : jet 1 (jet m P) (x,f x) ≠ 0 := by
    rw [show 1 = 0+1 from rfl,jet_succ,jet_zero,← jet_succ]
    exact p
  have w : ∀ᶠ z in 𝓝 x, jet m P (z,f z) = 0 → g z = f z := by
    filter_upwards [vertical_pair (jet_analytic a₀ m) n d h.continuousAt b,u]
      with z a e
    exact a (fun i hi ↦ by rw [show i = 0 by omega,jet_zero]; exact e)
  have j : ∀ᶠ z in 𝓝 x, ∀ i < m+1, jet i P (z,g z) = 0 := by
    apply (eventually_all_finite (Set.finite_Iio (m+1))).mpr
    intro i hi
    have J : AnalyticAt ℂ (fun z ↦ jet i P (z,g z)) x :=
      (jet_analytic a₀ i).comp_of_eq (analyticAt_id.prod h) (Prod.ext rfl b)
    rcases J.eventually_eq_zero_or_eventually_ne_zero with r|r
    · exact r
    exfalso
    apply l
    filter_upwards [r,w.filter_mono nhdsWithin_le_nhds] with z r W
    intro t
    exact r (by rw [W (t _ (Nat.lt_succ_self m))]; exact t _ hi)
  apply h.congr
  filter_upwards [vertical_pair a₀ p d h.continuousAt b,j,e] with z a t e
  exact a t e

/-- A continuous choice of a root of a holomorphic equation is itself
holomorphic wherever some finite vertical derivative is nonzero.
No assumption of simplicity, uniqueness, or a discriminant is used. -/
public theorem analytic_choice (a₀ : AnalyticAt ℂ P (x,f x)) (p : jet m P (x,f x) ≠ 0)
    (d : ∀ᶠ z in 𝓝 x, ContinuousAt f z) (e : ∀ᶠ z in 𝓝 x, P (z,f z) = 0) :
    AnalyticAt ℂ f x := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    have c₀ := d.self_of_nhds
    by_cases r : ∀ᶠ z in 𝓝[≠] x, ∃ i < m, jet i P (z,f z) ≠ 0
    · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ c₀
      have h : ∀ᶠ z in 𝓝 x, AnalyticAt ℂ P (z,f z) :=
        (tendsto_id.prodMk_nhds c₀.tendsto).eventually a₀.eventually_analyticAt
      filter_upwards [r,h.filter_mono nhdsWithin_le_nhds,
        (eventually_eventually_nhds.mpr d).filter_mono nhdsWithin_le_nhds,
        (eventually_eventually_nhds.mpr e).filter_mono nhdsWithin_le_nhds] with z b l u w
      obtain ⟨i,q,n⟩ := b
      exact (ih _ q l n u w).differentiableAt
    cases m with
    | zero => exact (p (by rw [jet_zero]; exact e.self_of_nhds)).elim
    | succ k =>
      by_cases w : jet k P (x,f x) = 0
      · apply full_order a₀ p w c₀ e
        intro t
        apply r
        filter_upwards [t] with z n
        by_contra! h
        exact n h
      exact ih _ (Nat.lt_succ_self k) a₀ w d e

end
end MandelbrotArea.Periods.Parapuzzle
