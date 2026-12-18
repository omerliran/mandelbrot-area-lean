module

public import MandelbrotArea.CrossingTimes
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A disk in the starting region from each quick crossing

Up to the first exit, the enlarged step disks stay in the original
connected component. The disk provided by the long step thus belongs
to the component being counted.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

namespace Track
variable (s : Track c p R N n w)
include s

public lemma inside (t : ball p R \ body c ⊆ D) (l : i < s.time k) :
    closedBall (w i) (4*dist (w (i+1)) (w i)) ⊆ D ∩ ball p (2*rad R k) := by
  intro x v
  have a := s.steps i (l.trans_le (s.le k))
  have b := a p s.pin
  have e : x ∈ ball p (2*rad R k) := by
    rw [mem_ball]
    linarith [mem_closedBall.mp v,dist_triangle x (w i) p,s.before l,
      dist_comm p (w i),dist_nonneg (x:=w (i+1)) (y:=w i)]
  exact ⟨t ⟨ball_subset_ball (small_rad s.pos k) e,a.disk v⟩,e⟩

public lemma stays (t : ball p R \ body c ⊆ D) (h : w 0 ∈ D) (l : i < s.time k) :
    closedBall (w i) (4*dist (w (i+1)) (w i)) ⊆ connectedComponentIn D (w 0) := by
  have a : w i ∈ connectedComponentIn D (w 0) := by
    induction i with
    | zero => exact mem_connectedComponentIn h
    | succ i ih =>
      have b := ih (by omega)
      rw [connectedComponentIn_eq b]
      exact isPreconnected_closedBall.subset_connectedComponentIn
        (mem_closedBall_self (by positivity)) ((s.inside t (by omega : i < s.time k)).trans
          inter_subset_left) (mem_closedBall.mpr (by
            linarith [dist_nonneg (x:=w (i+1)) (y:=w i)]))
  rw [connectedComponentIn_eq a]
  exact isPreconnected_closedBall.subset_connectedComponentIn
    (mem_closedBall_self (by positivity)) ((s.inside t l).trans inter_subset_left)

public theorem disk (t : ball p R \ body c ⊆ D) (h : w 0 ∈ D)
    (l : k < N) (b : 0 < L) (u : s.time k - s.time (k+1) ≤ L) :
    ∃ z, ball z (rad R k/(4*L)) ⊆ connectedComponentIn D (w 0) ∩ ball p (2*rad R k) := by
  obtain ⟨i,j,v⟩ := s.long_step l b u
  have e := dist_nonneg (x:=w (i+1)) (y:=w i)
  refine ⟨w i,(ball_subset_closedBall.trans (closedBall_subset_closedBall
    (show rad R k/(4*L) ≤ 4*dist (w (i+1)) (w i) by linarith))).trans ?_⟩
  exact subset_inter (s.stays t h j) ((s.inside t j).trans inter_subset_right)

@[expose] public def count (s : Track c p R N n w) (k : ℕ) := s.time k - s.time (k+1)

public lemma cost : ∑ k ∈ Finset.range N, s.count k ≤ n := by
  have e (m : ℕ) : (∑ k ∈ Finset.range m, s.count k) + s.time m = s.time 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,add_assoc,count,Nat.sub_add_cancel (s.anti (Nat.le_succ m))]
      exact ih
  exact le_trans (Nat.le_add_right _ (s.time N)) ((e N).trans_le (s.le 0))

end Track

end
end MandelbrotArea.Periods.Renorm.Separation
