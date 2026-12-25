module

public import MandelbrotArea.CenterDiskBranch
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
# Labeling two moving inverse sheets without monodromy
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
public lemma Duo.solve (p : Duo f U w x y) (e : (x-y)^2 = z^2) :
    Duo f U w ((x+y+z)/2) ((x+y-z)/2) := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with r|r
  · rw [← r,show (x+y+(x-y))/2 = x by ring,show (x+y-(x-y))/2 = y by ring]
    exact p
  rw [show (x+y+z)/2 = y by linear_combination r/2,
    show (x+y-z)/2 = x by linear_combination -r/2]
  exact ⟨p.right,p.left,p.distinct.symm⟩

/-- Choose ordered branches on the whole disk by taking a square root
of the discriminant of the two-point fiber. -/
public theorem Panel.pair (s : Panel F J L c R) (d : AnalyticOnNhd ℂ f (ball c R))
    (m : ∀ t ∈ ball c R, f t ∈ L t) (e : ∀ t ∈ ball c R, f t ≠ F t 0) :
    ∃ g h : ℂ → ℂ, AnalyticOnNhd ℂ g (ball c R) ∧ AnalyticOnNhd ℂ h (ball c R) ∧
      ∀ t ∈ ball c R, Duo (F t) (J t) (f t) (g t) (h t) := by
  have q (t) (j : t ∈ ball c R) : ∃ x y, Duo (F t) (J t) (f t) x y := by
    obtain ⟨x,y,p,_⟩ := two (s.fiber _ j) (m _ j) (e _ j)
    exact ⟨_,_,p⟩
  choose! X Y u using q
  let A := fun t ↦ X t + Y t
  let D := fun t ↦ (X t - Y t)^2
  have k (t) (j : t ∈ ball c R) : AnalyticAt ℂ A t ∧ AnalyticAt ℂ D t := by
    obtain ⟨g,h,p,r,o⟩ := s.local_pair j (d _ j) (m _ j) (e _ j)
    have v : ∀ᶠ z in 𝓝 t, g z + h z = A z ∧ (g z - h z)^2 = D z := by
      filter_upwards [o,isOpen_ball.eventually_mem j] with z i b
      exact i.invariants (s.fiber z b) (u _ b)
    exact ⟨(p.fun_add r).congr (v.mono fun _ l ↦ l.1),
      ((p.fun_sub r).fun_pow 2).congr (v.mono fun _ l ↦ l.2)⟩
  have a : AnalyticOnNhd ℂ A (ball c R) := fun t j ↦ (k _ j).1
  have b : AnalyticOnNhd ℂ D (ball c R) := fun t j ↦ (k _ j).2
  obtain ⟨w,l,_,v⟩ := b.exists_root (fun t j ↦ pow_ne_zero _
    (sub_ne_zero.mpr (u t j).distinct)) (by decide : (2:ℕ) ≠ 0)
  exact ⟨fun t ↦ (A t+w t)/2,fun t ↦ (A t-w t)/2,
    fun _ j ↦ ((a _ j).fun_add (l _ j)).div_const,
    fun _ j ↦ ((a _ j).fun_sub (l _ j)).div_const,
    fun _ j ↦ (u _ j).solve (v _ j)⟩

public lemma sheet (a₀ : AnalyticOnNhd ℂ f (ball c R))
    (b₀ : AnalyticOnNhd ℂ g (ball c R)) {h : ℂ → ℂ}
    (d : AnalyticOnNhd ℂ h (ball c R))
    (m : ∀ z ∈ ball c R, h z = f z ∨ h z = g z)
    (u : a ∈ ball c R) (e : h a ≠ g a) : EqOn h f (ball c R) := by
  apply d.eqOn_of_preconnected_of_eventuallyEq a₀ (convex_ball _ _).isPreconnected u
  filter_upwards [isOpen_ball.eventually_mem u,((d _ u).fun_sub (b₀ _ u)).continuousAt.eventually_ne
    (sub_ne_zero.mpr e)] with z j i
  exact (m z j).resolve_right (sub_ne_zero.mp i)

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
