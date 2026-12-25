module

public import MandelbrotArea.CenterDiskTwo
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Analytic dependence of the unordered inverse pair
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Trail
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {J L : ℂ → Set ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
/-- An analytic disk of quadratic-like maps. The moving sources are
open in the total space, with a common bound in the dynamical plane. -/
public structure Panel (F : ℂ → ℂ → ℂ) (J L : ℂ → Set ℂ) (c : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  fiber : ∀ a ∈ ball c R, QuadraticLike (F a) (J a) (L a)
  open_source : ∀ a ∈ ball c R, ∀ x ∈ J a, ∀ᶠ z : ℂ × ℂ in 𝓝 (a,x), z.2 ∈ J z.1
  joint : ∀ a ∈ ball c R, ∀ x ∈ J a, AnalyticAt ℂ (uncurry F) (a,x)
  bound : ∃ B ≥ (0:ℝ), ∀ a ∈ ball c R, ∀ x ∈ J a, ‖x‖ ≤ B

public lemma Panel.local_section (s : Panel F J L c R) (u : a ∈ ball c R)
    (d : AnalyticAt ℂ f a) (e : f a ≠ F a 0) (m : x ∈ J a) (r : F a x = f a) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = x ∧
      ∀ᶠ t in 𝓝 a, g t ∈ J t ∧ F t (g t) = f t := by
  let A := fun p : ℂ × ℂ ↦ F p.1 p.2 - f p.1
  have h : AnalyticAt ℂ A (a,x) := (s.joint _ u _ m).fun_sub
    (d.comp (f:=Prod.fst) analyticAt_fst)
  have k : deriv (fun z ↦ A (a,z)) x ≠ 0 := by
    change deriv (fun z ↦ F a z - f a) x ≠ 0
    rw [deriv_sub_const]
    exact regular (s.fiber a u) m (fun v ↦ e (by rwa [← v,eq_comm]))
  obtain ⟨g,p,y,l⟩ := Perturbation.implicit_zero h (sub_eq_zero.mpr r) k
  have t : Tendsto (fun t ↦ (t,g t)) (𝓝 a) (𝓝 (a,x)) := by
    rw [← y]
    exact continuousAt_id.tendsto.prodMk_nhds p.continuousAt.tendsto
  refine ⟨g,p,y,?_⟩
  filter_upwards [l,t.eventually (s.open_source _ u _ m)] with z w b
  exact ⟨b,sub_eq_zero.mp w⟩

public lemma Panel.local_pair (s : Panel F J L c R) (u : a ∈ ball c R)
    (d : AnalyticAt ℂ f a) (m : f a ∈ L a) (e : f a ≠ F a 0) :
    ∃ g h : ℂ → ℂ, AnalyticAt ℂ g a ∧ AnalyticAt ℂ h a ∧
      ∀ᶠ t in 𝓝 a, Duo (F t) (J t) (f t) (g t) (h t) := by
  obtain ⟨x,y,l,_⟩ := two (s.fiber _ u) m e
  obtain ⟨g,p,r,b⟩ := s.local_section u d e l.left.1 l.left.2
  obtain ⟨h,q,w,k⟩ := s.local_section u d e l.right.1 l.right.2
  have n : g a - h a ≠ 0 := sub_ne_zero.mpr (by rw [r,w];exact l.distinct)
  refine ⟨g,h,p,q,?_⟩
  filter_upwards [b,k,(p.fun_sub q).continuousAt.eventually_ne n] with t j i v
  exact ⟨j,i,sub_ne_zero.mp v⟩

public lemma Duo.invariants (s : QuadraticLike f U V) (p : Duo f U w x y)
    (q : Duo f U w a b) : x + y = a + b ∧ (x-y)^2 = (a-b)^2 := by
  have u := q.exhaust s p.left.1 p.left.2
  have v := q.exhaust s p.right.1 p.right.2
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (p.distinct rfl).elim
  · exact ⟨rfl,rfl⟩
  · exact ⟨add_comm _ _,by ring⟩
  exact (p.distinct rfl).elim

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
