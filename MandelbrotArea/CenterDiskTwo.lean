module

public import MandelbrotArea.CenterDiskSplit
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
# The two regular sheets over a noncritical value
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
/-- A pair of distinct solutions in the source. -/
public structure Duo (f : ℂ → ℂ) (U : Set ℂ) (w x y : ℂ) : Prop where
  left : x ∈ U ∧ f x = w
  right : y ∈ U ∧ f y = w
  distinct : x ≠ y

public lemma square (m : z ∈ Renorm.disk) : z^2 ∈ Renorm.disk := by
  rw [Renorm.disk,mem_ball_zero_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp m) (by decide)

public lemma two (s : QuadraticLike f U V) (u : w ∈ V) (k : w ≠ f 0) :
    ∃ x y, Duo f U w x y ∧ ∀ z ∈ U, f z = w → z = x ∨ z = y := by
  obtain ⟨φ,ψ,p,q,l,t⟩ := s.degree_two
  obtain ⟨v,b,d⟩ := q.bij.surjOn u
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < 2)
  have m : z ∈ Renorm.disk := by
    rw [Renorm.disk,mem_ball_zero_iff,norm_pow] at b
    exact mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z])
  have n : -z ∈ Renorm.disk := mem_ball_zero_iff.mpr (by rw [norm_neg];exact mem_ball_zero_iff.mp m)
  have e := (t _ m).trans d
  refine ⟨φ z,φ (-z),⟨⟨p.bij.mapsTo m,e⟩,⟨p.bij.mapsTo n,?_⟩,?_⟩,?_⟩
  · rw [t _ n,neg_sq,d]
  · intro j
    have a : z = 0 := by linear_combination (p.bij.injOn m n j)/2
    exact k (by rw [← e,a,l])
  intro a h g
  obtain ⟨v,i,rfl⟩ := p.bij.surjOn h
  have j := q.bij.injOn (square i) (square m) (((t _ i).symm.trans g).trans d.symm)
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ j).imp (congrArg φ) (congrArg φ)

public lemma Duo.exhaust (s : QuadraticLike f U V) (h : Duo f U w x y)
    (m : z ∈ U) (e : f z = w) : z = x ∨ z = y := by
  have k : w ≠ f 0 := by
    intro i
    exact h.distinct ((s.critical_fiber h.left.1 (h.left.2.trans i)).trans
      (s.critical_fiber h.right.1 (h.right.2.trans i)).symm)
  obtain ⟨_,_,_,t⟩ := two s (e ▸ s.maps m) k
  have a := t x h.left.1 h.left.2
  have b := t y h.right.1 h.right.2
  have d := t z m e
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> grind [h.distinct]

public lemma regular (s : QuadraticLike f U V) (m : x ∈ U) (e : x ≠ 0) : deriv f x ≠ 0 := by
  obtain ⟨φ,ψ,p,q,l,t⟩ := s.degree_two
  obtain ⟨z,i,rfl⟩ := p.bij.surjOn m
  have j : z ≠ 0 := fun u ↦ e (u ▸ l)
  have a := (s.analytic _ m).differentiableAt.hasDerivAt.comp z
    (p.analytic _ i).differentiableAt.hasDerivAt
  have b := (q.analytic _ (square i)).differentiableAt.hasDerivAt.comp
    (h:=fun z ↦ z^2) z (hasDerivAt_pow 2 z)
  have k := a.unique (b.congr_of_eventuallyEq
    (show f ∘ φ =ᶠ[𝓝 z] ψ ∘ (fun v ↦ v^2) from
      (isOpen_ball.eventually_mem i).mono fun _ u ↦ t _ u))
  intro d
  have u := q.bij.injOn.deriv_ne_zero isOpen_ball (square i) (q.analytic _ (square i))
  simp [d,u,j] at k

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
