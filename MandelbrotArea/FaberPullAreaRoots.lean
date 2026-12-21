module

public import MandelbrotArea.FaberPullAreaEscape
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Disjoint disks about inverse images of zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Susceptibility (tree at_zero)
open Periods.Distortion (ball_area)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


open scoped Classical in
@[expose] public def roots (c : ℂ) (n : ℕ) (R : ℝ) :=
  (tree c n).filter fun x ↦ ∃ g, Branch c n 0 (R/2) g ∧ g 0 = x

@[expose] public def rad (c : ℂ) (n : ℕ) (R : ℝ) (x : ℂ) :=
  R * ‖(deriv ((quad c)^[n]) x)⁻¹‖ / 16

public lemma root_iff :
    x ∈ roots c n R ↔ (quad c)^[n] x = 0 ∧ ∃ g, Branch c n 0 (R/2) g ∧ g 0 = x := by
  classical
  rw [roots,Finset.mem_filter,at_zero]

public lemma rad_nonneg (p : 0 < R) (c : ℂ) (n : ℕ) (x : ℂ) : 0 ≤ rad c n R x := by
  unfold rad
  positivity

public lemma rad_eq (p : 0 < R) (h : Branch c n 0 (R/2) g) :
    rad c n R (g 0) = R * ‖deriv g 0‖ / 16 := by
  have s := h.inverse (mem_ball_self (half_pos p))
  have t : deriv ((quad c)^[n]) (g 0) ≠ 0 :=
    left_ne_zero_of_mul (by rw [s];exact one_ne_zero :
      deriv ((quad c)^[n]) (g 0) * deriv g 0 ≠ 0)
  rw [rad,(mul_eq_one_iff_inv_eq₀ t).mp s]

public lemma root_cover (p : 0 < R) (h : Branch c n 0 (R/2) g) :
    ball (g 0) (2*rad c n R (g 0)) ⊆ g '' ball 0 (R/2) := by
  rw [rad_eq p h,show 2 * (R * ‖deriv g 0‖ / 16) = R/2 * ‖deriv g 0‖ / 4 by ring]
  exact h.cover

public lemma separation (p : 0 < R) (a : x ∈ roots c n R)
    (b : y ∈ roots c n R) (e : x ≠ y) : 2*rad c n R x ≤ dist y x := by
  obtain ⟨_,g,d,rfl⟩ := root_iff.mp a
  by_contra! l
  obtain ⟨z,u,rfl⟩ := root_cover p d (mem_ball.mpr l)
  have k := (d.right z u).symm.trans (root_iff.mp b).1
  exact e (congrArg g k.symm)

public lemma packed (c : ℂ) (n : ℕ) (p : 0 < R) :
    (roots c n R : Set ℂ).PairwiseDisjoint fun x ↦ ball x (rad c n R x) := by
  intro x h y k e
  refine Set.disjoint_left.mpr fun z v b ↦ ?_
  have i := separation p h k e
  have j := separation p k h (Ne.symm e)
  linarith only [i,j,dist_comm x y,dist_comm x z,dist_triangle x z y,
    mem_ball.mp v,mem_ball.mp b]

public lemma root_union (a : c ∈ M) (n : ℕ) (p : 0 < R) (q : R ≤ 1) :
    (⋃ x ∈ roots c n R, ball x (rad c n R x)) ⊆ ball (0:ℂ) 4 := by
  intro y m
  obtain ⟨x,h,d⟩ := mem_iUnion₂.mp m
  obtain ⟨_,g,k,rfl⟩ := root_iff.mp h
  have r := rad_nonneg p c n (g 0)
  obtain ⟨z,l,rfl⟩ := root_cover p k (ball_subset_ball (by linarith only [r]) d)
  exact mem_ball_zero_iff.mpr ((k.bound a (by rw [norm_zero];linarith only [q]) l).trans_lt
    (by norm_num))
end
end MandelbrotArea.Faber.Pull
