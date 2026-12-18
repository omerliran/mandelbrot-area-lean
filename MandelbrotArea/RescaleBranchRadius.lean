module

public import MandelbrotArea.RescaleBranchTravel
public import MandelbrotArea.RamifiedReach
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The continuation radius of one preimage asymptotically detects the nearest center
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Branch
open Powers
variable {C L : ℝ}

public lemma Good.free (h : Good c z n C) (d : 0 < C)
    (p : 0 < ‖z‖) (u : (quad c)^[n+1] z = 0) (i : ℕ) (l : i < n+1) :
    critical i c ≠ 0 := by
  intro e
  by_cases b : i < n
  · have a := h.earlier i b
    rw [e,norm_zero] at a
    exact (show 0 < 8000*C*‖z‖ by positivity).not_ge a
  obtain rfl := show i = n by omega
  obtain ⟨r,H,q⟩ := h.chart p d
  rw [iterate_succ_apply] at u
  rw [critical_eq] at e
  have t := H.injective le_rfl (mem_ball_self (by have := H.radius; positivity))
    (show quad c z ∈ ball c (64*r) by
      rw [mem_ball,dist_comm,Ramified.offset_sq]
      linarith only [q,H.radius,sq_nonneg ‖z‖]) (e.trans u.symm)
  have j := Ramified.offset_sq c z
  rw [← t,dist_self] at j
  exact (sq_pos_of_pos p).ne j

public theorem mark_radius (a : 1 ≤ A) (v : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c z : ℂ} {n : ℕ}, c ∉ attracting → Mark c z n A B →
      proximity c n ≤ Ramified.reach c z (n+1) ∧
      Ramified.reach c z (n+1) ≤ (1+δ)*proximity c n := by
  let L := (1+δ)*7/δ
  obtain ⟨B,C,b,d,s⟩ := travel a (L:=L) (by unfold L; positivity) le_rfl
  refine ⟨B,b,?_⟩
  intro c z n h m
  have p := proximity_pos h n
  have j : Ramified.Regular c z (n+1) (proximity c n) :=
    moving (gap_clear c n) le_rfl m.ends p
  refine ⟨le_csSup (Ramified.bounded c z (Nat.succ_pos n)) j,
    csSup_le ⟨_,j⟩ ?_⟩
  rintro R ⟨f,g,rfl⟩
  by_contra! e
  let r := proximity c n
  let D := δ*r/7
  have u : 0 < D := by unfold D r; positivity
  have w : r+7*D ≤ (1+δ)*r := by unfold D; linarith
  have t : (1+δ)*r ≤ L*D := by unfold L D; exact le_of_eq (by field_simp)
  have q : Pull c ((1+δ)*r) (n+1) f := Route.restrict g (ball_subset_ball e.le)
  let H := closest c n
  let x := (central H).val
  have y : x ∈ closedBall c r := mem_closedBall.mpr (by rw [dist_comm]; exact le_rfl)
  have i : x ∈ ball c R := closedBall_subset_ball ((by linarith only [w,u] : r < (1+δ)*r).trans e) y
  have F := s h q u w t m _ y
  have U : f x ≠ 0 := g.simple_root (Nat.succ_pos _) i
  exact F.free (one_pos.trans_le d) (norm_pos_iff.mpr U) (g.ends _ i) (period H-1) (by
    have k : period H ≤ n+1 := (closest_spec c n).1
    have o := period_pos H
    omega) (central_hit H).hit

public theorem radius (a : 1 ≤ A) (v : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → ‖dyn c (n+1)‖ ≤ A →
      Contacts.Deep c n B → ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ 100*‖critical n c‖ ∧
        (quad c)^[n+1] z = 0 ∧ proximity c n ≤ Ramified.reach c z (n+1) ∧
        Ramified.reach c z (n+1) ≤ (1+δ)*proximity c n := by
  obtain ⟨K,k,j⟩ := mark_radius (by linarith only [a] : 1 ≤ 200*A) v
  refine ⟨max 8000 (100*K),by linarith only [le_max_left (8000:ℝ) (100*K)],?_⟩
  intro c n s u e
  obtain ⟨z,h,l⟩ := mark s a u k e
  exact ⟨z,h.nonzero,l,h.ends,j s h⟩

end Branch

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
