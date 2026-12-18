module

public import MandelbrotArea.RadialSumDifference
public import MandelbrotArea.DiskAttraction
public import MandelbrotArea.TrappingPhase
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
/-!
# Compact sets mapped into their interior force an attracting cycle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Stationary

open Renorm
variable {Y X : Set ℂ}

public lemma return_pair (m : MapsTo f Y Y) (k : IsCompact Y)
    (a : Y.Nonempty) (p : 0 < r) :
    ∃ x ∈ Y, ∃ i : ℕ, 0 < i ∧ dist (f^[i] x) x < r := by
  obtain ⟨z,b⟩ := a
  obtain ⟨w,_,φ,h,t⟩ := k.tendsto_subseq (x:=fun i ↦ f^[i] z)
    (fun i ↦ m.iterate i b)
  obtain ⟨N,q⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp t (r/2) (by positivity))
  have l := h (Nat.lt_succ_self N)
  refine ⟨_, m.iterate (φ N) b, φ (N+1)-φ N,Nat.sub_pos_of_lt l,?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel l.le]
  exact (dist_triangle_right _ _ w).trans_lt
    ((add_lt_add (q _ (Nat.le_succ N)) (q _ le_rfl)).trans_eq (add_halves r))

public lemma disk_cycle (m : MapsTo f Y Y) (k : IsCompact Y)
    (a : Y.Nonempty) (p : 0 < r) (d : Differentiable ℂ f)
    (u : ∀ x ∈ Y, ∀ z ∈ closedBall x r, ‖deriv f z‖ ≤ 1/2) :
    ∃ x : ℂ, ∃ i : ℕ, MapsTo (f^[i]) (ball x r) (closedBall x (3*r/4)) := by
  obtain ⟨x,e,i,v,b⟩ := return_pair m k a (by positivity : 0 < r/4)
  refine ⟨x,i,?_⟩
  intro z l
  have h (j : ℕ) : dist (f^[j] z) (f^[j] x) ≤ r ∧
      dist (f^[j+1] z) (f^[j+1] x) ≤ r/2 := by
    induction j with
    | zero =>
      have g := (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ d y) (u _ e) (mem_closedBall_self p.le) (ball_subset_closedBall l)
      rw [← dist_eq_norm,← dist_eq_norm] at g
      exact ⟨(mem_ball.mp l).le,show dist (f z) (f x) ≤ r/2 by linarith [mem_ball.mp l]⟩
    | succ j w =>
      have o : f^[j+1] x ∈ Y := m.iterate _ e
      have q : dist (f^[j+1] z) (f^[j+1] x) ≤ r := by linarith [w.2]
      have g := (convex_closedBall (f^[j+1] x) r).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ d y) (u _ o) (mem_closedBall_self p.le) (mem_closedBall.mpr q)
      rw [← dist_eq_norm,← dist_eq_norm] at g
      refine ⟨q,?_⟩
      simp only [iterate_succ_apply' f (j+1)]
      linarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  exact mem_closedBall.mpr (by
    linarith [(h j).2,dist_triangle (f^[j+1] z) (f^[j+1] x) x])

public theorem attracts (k : IsCompact X) (a : X.Nonempty)
    (m : MapsTo (quad c) X (_root_.interior X)) : c ∈ attracting := by
  let Y := quad c '' X
  have d : Differentiable ℂ (quad c) := fun z ↦ (state c z 1).2.differentiableAt
  have g : IsCompact Y := k.image d.continuous
  have s : Y ⊆ _root_.interior X := m.image_subset
  obtain ⟨δ,p,t⟩ := g.exists_thickening_subset_open isOpen_interior s
  obtain ⟨R,b⟩ := k.isBounded.subset_ball (0:ℂ)
  obtain ⟨z,e⟩ := a
  have o := ((norm_nonneg z).trans_lt (mem_ball_zero_iff.mp (b e)))
  let r : NNReal := ⟨δ/2,by positivity⟩
  let K := cthickening (r:ℝ) Y
  have y : 0 < (r:ℝ) := by change 0 < δ/2; positivity
  have w : StrictImage (_root_.interior X) K (quad c) R := by
    refine ⟨o,interior_subset.trans b,isOpen_interior,g.cthickening,?_,d.differentiableOn,?_⟩
    · exact (cthickening_subset_thickening (δ₁:=r) (by change δ/2 < δ; linarith) Y).trans t
    intro x v
    exact closedBall_subset_cthickening
      (show quad c x ∈ Y from mem_image_of_mem _ (interior_subset v)) _ (mem_closedBall_self y.le)
  obtain ⟨n,h⟩ := w.contracts (by norm_num : 0 < (1:ℝ)/2)
  have l : MapsTo (quad c) Y Y := fun _ v ↦ mem_image_of_mem _ (interior_subset (s v))
  obtain ⟨x,i,u⟩ := disk_cycle (l.iterate n) g ⟨_,mem_image_of_mem _ e⟩ y (d.iterate _)
    (fun _ v _ e ↦ (h _ (closedBall_subset_cthickening v _ e)).le)
  rw [← iterate_mul] at u
  exact mem_iUnion.mpr ⟨_,Visits.disk_attracts (by positivity) (by linarith) u⟩

end Stationary

end
end MandelbrotArea.Periods.RadialSum
