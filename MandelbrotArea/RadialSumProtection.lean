module

public import MandelbrotArea.RadialSumInvariance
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
# The attracting locus by a single quadratic step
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
variable {X : Set ℂ}

public theorem protected_cycle (h : Attracts c z p) :
    ∃ X : Set ℂ, IsCompact X ∧ X.Nonempty ∧ MapsTo (quad c) X (_root_.interior X) := by
  obtain ⟨R,d,a,b,l,_,u⟩ := trap h
  have v : d*R < R := mul_lt_of_lt_one_left a l
  let ρ (j : ℕ) := R - (R-d*R)/(j+2:ℝ)
  have p0 : d*R < ρ 0 := by unfold ρ; push_cast; linarith
  have p1 (j : ℕ) : ρ j < R := sub_lt_self _ (div_pos (sub_pos.mpr v) (by positivity))
  have p2 (j : ℕ) : ρ j < ρ (j+1) := sub_lt_sub_left
    (div_lt_div_of_pos_left (sub_pos.mpr v) (by positivity) (by push_cast; linarith)) _
  let P (i : ℕ) := (quad c)^[i] '' closedBall z (ρ i)
  let X := ⋃ i : Fin p, P i
  have k : IsCompact X := isCompact_iUnion fun i ↦
    (isCompact_closedBall z (ρ i.val)).image
      (continuous_iff_continuousAt.mpr fun _ ↦ (state _ _ _).2.continuousAt)
  have t (i : ℕ) (e : i < p) : (quad c)^[i] '' ball z (ρ i) ⊆ _root_.interior X := by
    apply interior_maximal _ (iterate_open _ _ _ isOpen_ball)
    exact (image_mono ball_subset_closedBall).trans (subset_iUnion (fun j : Fin p ↦ P j) ⟨i,e⟩)
  refine ⟨X,k,⟨z,t 0 h.pos (mem_image_of_mem _ (mem_ball_self ((mul_pos b a).trans p0))) |>
    interior_subset⟩,?_⟩
  intro x e
  obtain ⟨i,y,j,rfl⟩ := mem_iUnion.mp e
  rw [← iterate_succ_apply' (quad c)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with q|q
  · rw [q]
    have g := (convex_closedBall z R).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (state c y p).2.differentiableAt) u (mem_closedBall_self a.le)
      (closedBall_subset_closedBall (p1 i.val).le j)
    rw [h.fix,← dist_eq_norm,← dist_eq_norm] at g
    have w := g.trans_lt ((mul_lt_mul_of_pos_left
      ((mem_closedBall.mp j).trans_lt (p1 _)) b).trans p0)
    exact t 0 h.pos (mem_image_of_mem _ (mem_ball.mpr w))
  · exact t _ q (mem_image_of_mem _ (closedBall_subset_ball (p2 _) j))

public lemma radius (h : ‖c‖ ≤ 2) (k : IsCompact X) (m : MapsTo (quad c) X X) :
    X ⊆ closedBall 0 2 := by
  intro z e
  obtain ⟨y,t,v⟩ := k.exists_isMaxOn ⟨z,e⟩ continuous_norm.continuousOn
  apply mem_closedBall_zero_iff.mpr
  apply (show ‖z‖ ≤ ‖y‖ from v e).trans
  have a := norm_sub_norm_le (y^2) (-c)
  rw [norm_pow,norm_neg,sub_neg_eq_add] at a
  have b : ‖y^2+c‖ ≤ ‖y‖ := v (m t)
  nlinarith

public theorem single_step :
    c ∈ attracting ↔
      ∃ X : Set ℂ, IsCompact X ∧ X.Nonempty ∧ X ⊆ closedBall 0 2 ∧
        MapsTo (quad c) X (_root_.interior X) := by
  constructor
  · intro t
    obtain ⟨_,v⟩ := mem_iUnion.mp t
    obtain ⟨_,h⟩ := mem_test.mp v
    obtain ⟨X,k,a,m⟩ := protected_cycle h
    exact ⟨X,k,a,radius (critical_bound (all_subset t) 0) k (m.mono_right interior_subset),m⟩
  · rintro ⟨X,k,a,_,m⟩
    exact attracts k a m

end Stationary

end
end MandelbrotArea.Periods.RadialSum
