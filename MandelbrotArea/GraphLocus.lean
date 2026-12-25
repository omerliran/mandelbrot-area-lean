module

public import MandelbrotArea.GraphChoice
public import MandelbrotArea.HolonomyNull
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
# Null transfer for continuous selections of analytic fibers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Perturbation

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- Local holomorphic equations, allowing any number of equations on
one common bidisk. Each point outside the locus must be separated by
one of them. -/
@[expose] public def CutAt (Z : Set (ℂ × ℂ)) (x y : ℂ) : Prop :=
  ∃ r > 0, ∀ p ∈ ball x r ×ˢ ball y r, p ∉ Z →
    ∃ P : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ P (ball x r ×ˢ ball y r) ∧
      (∀ t ∈ (ball x r ×ˢ ball y r) ∩ Z, P t = 0) ∧ P p ≠ 0

variable {Z : Set (ℂ × ℂ)}

private lemma finite_vertical (d : AnalyticOnNhd ℂ P (ball x r ×ˢ ball y r))
    (s : z ∈ ball x r) (t : w ∈ ball y r) (e : P (z,w) ≠ 0) :
    ∃ n, jet n P (z,y) ≠ 0 := by
  let g := fun t ↦ P (z,t)
  have a : AnalyticOnNhd ℂ g (ball y r) := fun b l ↦
    (d _ ⟨s,l⟩).comp (analyticAt_const.prod analyticAt_id)
  have m : y ∈ ball y r := mem_ball_self (pos_of_mem_ball t)
  have n : analyticOrderAt g y ≠ ⊤ := by
    intro h
    have h' : g =ᶠ[𝓝 y] (fun _ ↦ 0) := analyticOrderAt_eq_top.mp h
    exact e (a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected m h' t)
  obtain ⟨i,b⟩ := ENat.ne_top_iff_exists.mp n
  exact ⟨i,((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (a _ m)).mp b.symm).2⟩

/-- A continuous local section of a locus cut out by holomorphic
equations is analytic wherever its vertical fiber is isolated. -/
public theorem CutAt.section_analytic (u : CutAt Z x (f x))
    (d : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (e : ∀ᶠ z in 𝓝 x, (z,f z) ∈ Z)
    (v : ∀ᶠ w in 𝓝[≠] (f x), (x,w) ∉ Z) :
    AnalyticAt ℂ f x := by
  obtain ⟨r,p,h⟩ := u
  have k₀ : ∀ᶠ z in 𝓝[≠] (f x), z ∈ ball (f x) r :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (f x) p)
  obtain ⟨w,l,n⟩ := (k₀.and v).exists
  have m := mem_ball_self (x:=x) p
  obtain ⟨P,a,k,o⟩ := h (x,w) ⟨m,l⟩ n
  obtain ⟨i,j⟩ := finite_vertical a m l o
  apply analytic_choice (a _ ⟨m,mem_ball_self p⟩) j d
  filter_upwards [ball_mem_nhds x p,d.self_of_nhds (ball_mem_nhds _ p),e] with z y₀ z₀ m
  exact k _ ⟨⟨y₀,z₀⟩,m⟩

/-- A family of continuous choices from isolated analytic fibers
transfers planar null sets in both directions along a parameter
domain. The labels need not themselves vary analytically. -/
public theorem analytic_fiber_transfer {W : ι → Set (ℂ × ℂ)} {J : Set ι}
    {F : ℂ → ι → ℂ}
    (o : IsOpen U) (b : IsPreconnected U)
    (d : ∀ i ∈ J, ContinuousOn (fun z ↦ F z i) U)
    (j : ∀ z ∈ U, InjOn (F z) J)
    (h : ∀ i ∈ J, ∀ z ∈ U, CutAt (W i) z (F z i))
    (e : ∀ i ∈ J, ∀ z ∈ U, (z,F z i) ∈ W i)
    (v : ∀ i ∈ J, ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] (F z i), (z,w) ∉ W i)
    (p : x ∈ U) (q : y ∈ U) :
    volume (F x '' J) = 0 ↔ volume (F y '' J) = 0 := by
  apply null_slices o b _ j p q
  intro i m z t
  apply (h i m z t).section_analytic (v:=v i m z t)
  · filter_upwards [o.mem_nhds t] with w l
    exact (d i m).continuousAt (o.mem_nhds l)
  filter_upwards [o.mem_nhds t] with w l
  exact e i m w l

/-- The horizontal sheet is locally the only possible branch, including
when the parameter in the first coordinate is varied. -/
@[expose] public def OnlySheet (Z : Set (ℂ × ℂ)) (x y : ℂ) : Prop :=
  ∀ᶠ p in 𝓝 (x,y), p ∈ Z → p.2 = y

public lemma OnlySheet.near (h : OnlySheet Z x y) :
    ∀ᶠ z in 𝓝 x, OnlySheet Z z y :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (eventually_eventually_nhds.mpr h)

/-- If a fiber germ does not fill a neighborhood, all sufficiently
close *other* parameters have an isolating bidisk. The first vertical
jet that does not vanish identically along the axis detects the
exceptional parameters. -/
public theorem CutAt.punctured (h : CutAt Z x y) (l : (x,y) ∉ interior Z) :
    ∀ᶠ z in 𝓝[≠] x, OnlySheet Z z y := by
  obtain ⟨R,p,u⟩ := h
  let D := ball x R ×ˢ ball y R
  have o : IsOpen D := isOpen_ball.prod isOpen_ball
  have b : ¬D ⊆ Z := fun e ↦ l ((o.subset_interior_iff.mpr e)
    ⟨mem_ball_self p,mem_ball_self p⟩)
  obtain ⟨⟨a,b⟩,⟨j,k⟩,w⟩ := not_subset.mp b
  obtain ⟨P,d,m,n⟩ := u (a,b) ⟨j,k⟩ w
  obtain ⟨i,r⟩ := finite_vertical d j k n
  have A : ∃ i, ∃ t ∈ ball x R, jet i P (t,y) ≠ 0 := ⟨i,a,j,r⟩
  let N := Nat.find A
  obtain ⟨v,v₀,v₁⟩ := Nat.find_spec A
  have f : AnalyticOnNhd ℂ (fun t ↦ jet N P (t,y)) (ball x R) := fun t l ↦
    (jet_analytic (d _ ⟨l,mem_ball_self p⟩) _).comp (analyticAt_id.prod analyticAt_const)
  have g : ∀ᶠ z in 𝓝[≠] x, jet N P (z,y) ≠ 0 := by
    by_contra! e
    exact v₁ (f.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball _ _).isPreconnected (mem_ball_self p) e v₀)
  filter_upwards [g,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p)] with z z₀ z₁
  obtain ⟨δ,q,t⟩ := vertical_ball (d _ ⟨z₁,mem_ball_self p⟩) z₀
  have T : ∀ᶠ z' in 𝓝 (z,y), z' ∈ D := o.mem_nhds ⟨z₁,mem_ball_self p⟩
  unfold OnlySheet
  filter_upwards [T,(continuous_fst.tendsto (z,y)).eventually t,
    (continuous_snd.tendsto (z,y)) (ball_mem_nhds y q)] with z' zD e l'
  intro zZ
  apply Eq.symm
  apply e y (mem_ball_self q) z'.2 l' _ (m z' ⟨zD,zZ⟩)
  exact fun i l ↦ Classical.byContradiction fun e ↦ Nat.find_min A l ⟨z'.1,zD.1,e⟩

/-- Analytic loci cannot fill a neighborhood along just part of a
connected axis. The local equations can change between charts. -/
public theorem axis_interior (b : IsPreconnected U) (h : ∀ z ∈ U, CutAt Z z y)
    (j : a ∈ U) (k : c ∈ U) :
    (a,y) ∈ interior Z ↔ (c,y) ∈ interior Z := by
  let P := fun z ↦ (z,y) ∈ interior Z
  refine b.induction₂ (fun s t ↦ P s ↔ P t) ?_
    (fun _ _ _ _ _ _ l r ↦ l.trans r) (fun _ _ _ _ l ↦ l.symm) j k
  intro z u
  obtain ⟨r,p,m⟩ := h z u
  let D := ball z r ×ˢ ball y r
  have o : IsOpen D := isOpen_ball.prod isOpen_ball
  have g : IsPreconnected D :=
    (convex_ball _ _).isPreconnected.prod (convex_ball _ _).isPreconnected
  have t (v w : ℂ) (l : v ∈ ball z r) (e : w ∈ ball z r) (d : P v) : P w := by
    have q : D ⊆ Z := by
      intro x f
      by_contra n
      obtain ⟨F,a,b,c⟩ := m _ f n
      have j : (v,y) ∈ D := ⟨l,mem_ball_self p⟩
      apply c
      apply a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const g j _ f
      filter_upwards [o.mem_nhds j,mem_interior_iff_mem_nhds.mp d] with i r s
      exact b i ⟨r,s⟩
    exact o.subset_interior_iff.mpr q ⟨e,mem_ball_self p⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z p)] with a v
  exact ⟨t _ _ (mem_ball_self p) v,t _ _ v (mem_ball_self p)⟩

end
end MandelbrotArea.Periods.Parapuzzle
