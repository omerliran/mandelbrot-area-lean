module

public import MandelbrotArea.TipCutChoice
public import MandelbrotArea.TipCutTube
public import MandelbrotArea.TipCutGood
public import MandelbrotArea.TipCutTimes
public import MandelbrotArea.TipCutClear
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.UrysohnsLemma

/-!
# Moving cuts recover a homotopy of the exact compact middles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V O : Set ℂ} {x y z : ℂ} {γ η ρ τ α β ξ : C(I,ℂ)}
  {H F : I × I → ℂ} {W : Set (I × I)} {s t : I}

private theorem trim_square (c : Continuous H)
    (a : ∀ t, H (0,tipTime 1 t) = η t) (b : ∀ t, H (1,tipTime 1 t) = ξ t)
    (m : ∀ z : I × I, z.2 ≠ 0 → z.2 ≠ 1 → H z ∉ M)
    {s : C(I,I)} (s₀ : s 0 = 1) (s₁ : s 1 = 1) (spos : ∀ u, 0 < s u)
    (r : ∀ u, (u,s u) ∈ tipGood H U V) :
    ∃ F, TipSquare Mᶜ U V η ξ F := by
  let T (v : I × I) := tipTime (s v.1) v.2
  have ts : Continuous (fun q : I × I => (s q.1,q.2)) :=
    (s.continuous.comp continuous_fst).prodMk continuous_snd
  have tt := tipTime_cont.comp ts
  have u : Continuous T := tt
  refine ⟨fun v => H (v.1,T v),c.comp (continuous_fst.prodMk u),?_,?_,?_,?_,?_⟩
  · intro t
    change H (0,tipTime (s 0) t) = η t
    rw [s₀]
    exact a t
  · intro t
    change H (1,tipTime (s 1) t) = ξ t
    rw [s₁]
    exact b t
  · intro u
    change H (u,tipTime (s u) 0) ∈ U
    rw [tipTime_zero]
    exact (r u).1
  · intro u
    change H (u,tipTime (s u) 1) ∈ V
    rw [tipTime_one]
    exact (r u).2
  intro t
  obtain ⟨l',r'⟩ := tipTime_ne (spos t.1) t.2
  exact m (t.1,T t) l' r'

/-- A homotopy of capped paths yields a motion between the exact
compact middles, with the two tips constrained to their own open sets. -/
public theorem CapJoin.cut (h : CapJoin M U V x y γ η ρ)
    (k : CapJoin M U V x y α ξ β) (o : IsOpen U) (w : IsOpen V)
    (e : Same M h.path k.path) : ∃ F, TipSquare Mᶜ U V η ξ F := by
  obtain ⟨A,c,a,b,p,q,m⟩ := e.square
  have v := tipGood_open c o w
  have z := tipGood_mark (fun u => (p u).trans h.zero) (fun u => (q u).trans h.one)
    (show x ∈ U from h.first.start ▸ h.first.inside 0)
    (show y ∈ V from h.last.start ▸ h.last.inside 0)
  obtain ⟨_,l,f,_,d,i,j,n⟩ := tip_tube v z (h.good a) (k.good b)
  obtain ⟨s,s₀,s₁,spos,r⟩ := tip_choice l f d i j n
  exact trim_square c (fun t => (a _).trans (h.tipTime t)) (fun t => (b _).trans (k.tipTime t))
    m s₀ s₁ spos r

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
