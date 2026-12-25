module

public import MandelbrotArea.CenterDiskCollision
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
# Center accumulation without any continuity of the chosen labels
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
public lemma periodic (s : Ends f U (n+1) 0) : (0:ℂ) ∈ filled f U := by
  have p : IsPeriodicPt f (n+1) 0 := s.2
  intro i
  rw [← p.iterate_mod_apply i]
  exact s.1 _ (Nat.mod_lt i (Nat.succ_pos n)).le

public lemma center (s : Ends f U (n+1) 0) (w₀ : Principal f U w H) : w ∈ centers := by
  obtain ⟨_,_,j,_,q⟩ := w₀.near
  have h (i : ℕ) : (quad w)^[i] 0 = H (f^[i] 0) := by
    induction i with
    | zero => exact w₀.zero.symm
    | succ i k =>
      have a : f^[i] 0 ∈ filled f U := fun m ↦ by rw [← iterate_add_apply]; exact periodic s _
      rw [iterate_succ_apply',k,iterate_succ_apply',q _ (j a)]
  exact ⟨n,by rw [← zero_start,h,s.2,w₀.zero]⟩

public lemma Panel.sub (s : Panel F J L c R) (p : 0 < r) (b : ball a r ⊆ ball c R) :
    Panel F J L a r := by
  obtain ⟨B,h,k⟩ := s.bound
  exact ⟨p,fun _ i ↦ s.fiber _ (b i),fun _ i ↦ s.open_source _ (b i),
    fun _ i ↦ s.joint _ (b i),B,h,fun _ i ↦ k _ (b i)⟩

/-- One principal chart per member suffices. Any choices detect
arbitrarily close centers on approaching an escaping member. -/
public theorem Panel.accumulation (s : Panel F J L c R)
    (j : ∀ t ∈ ball c R, ∃ H : ℂ ≃ₜ ℂ, Principal (F t) (J t) (f t) H)
    (l : a ∈ ball c R) (h : f a ∈ M) (e : a ∈ closure (f ⁻¹' M)ᶜ) :
    a ∈ closure ({t ∈ ball c R | ∃ n, Ends (F t) (J t) (n+1) 0} ∩ f ⁻¹' centers) := by
  obtain ⟨H,r⟩ := j _ l
  apply Metric.mem_closure_iff.mpr
  intro ε p
  obtain ⟨δ,u,v⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds l)
  have y := lt_min u p
  have b := (ball_subset_ball (min_le_left δ ε)).trans v
  obtain ⟨x,k,d⟩ := Metric.mem_closure_iff.mp e _ y
  have m := mem_ball.mpr (lt_of_eq_of_lt (dist_comm x a) d)
  obtain ⟨G,q⟩ := j _ (b m)
  obtain ⟨t,w,n,z⟩ := (s.sub y b).has_center m r q
    (r.critical.mp h) (mt q.critical.mpr k)
  obtain ⟨_,g⟩ := j _ (b w)
  exact ⟨t,⟨⟨b w,n,z⟩,center z g⟩,by rw [dist_comm];exact (lt_min_iff.mp (mem_ball.mp w)).2⟩

public theorem Panel.boundary (s : Panel F J L c R)
    (j : ∀ t ∈ ball c R, ∃ H : ℂ ≃ₜ ℂ, Principal (F t) (J t) (f t) H)
    (l : a ∈ ball c R) (h : f a ∈ M) (e : a ∉ interior (f ⁻¹' M)) :
    a ∈ closure (f ⁻¹' interior M) := by
  have m : centers ⊆ interior M :=
    centers_subset.trans (interior_maximal all_subset attracting_open)
  rw [← mem_compl_iff,← closure_compl] at e
  exact closure_mono (inter_subset_right.trans (preimage_mono m)) (s.accumulation j l h e)

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
