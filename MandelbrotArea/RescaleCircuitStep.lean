module

public import MandelbrotArea.RescaleCircuitBound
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
# A step that controls the critical orbit throughout a disk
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public theorem followed (l : 1 ≤ L) (b : 1 ≤ A) :
    ∃ T : ℝ, A ≤ T ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, Q ≤ B ∧
      ∀ {a c : ℂ} {f : ℂ → ℂ} {n : ℕ} {D : ℝ}, c ∉ attracting → 0 < D → dist a c ≤ L*D →
      Pull a (8*D) (n+1) f → Mark a (f a) n A B →
      ∀ x ∈ closedBall a D, Mark x (f x) n T Q := by
  have b₀ := one_pos.trans_le b
  obtain ⟨P,p,t⟩ := nearby l (by positivity : 0 < 4*A)
  refine ⟨A+2*P,by linarith,?_⟩
  intro Q q
  let C := A+2*P+Q
  have d : 0 < C := by unfold C; linarith
  have u : 1 ≤ 20000*C := by unfold C; linarith
  obtain ⟨K,k,F⟩ := Branch.spacing 3 u
  let B := 8000*(A+K+C)
  have r : 8000*A ≤ B := by unfold B; linarith
  refine ⟨B,by unfold B C; linarith,?_⟩
  intro a c f n D s g w j e x y
  have J := F (r:=3*D) j g (by linarith) le_rfl (e.further b k (by unfold B; linarith))
  have V (x) (i : x ∈ closedBall a (3*D)) : Spaced x (f x) n 1 := by
    intro m o
    exact (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans (J x i m o)
  have Y := t s g w j V ((e.good le_rfl r).weight e.nonzero b₀).2
  have W : closedBall a D ⊆ ball a (8*D) := closedBall_subset_ball (by linarith)
  have H : ∀ t ∈ closedBall a D, Spaced t (f t) n (20000*C) :=
    fun t v ↦ J t (closedBall_subset_closedBall (by linarith only [g]) v)
  have Z (t) (v : t ∈ closedBall a D) : 2*‖mulAt t (f t) (n+1)‖ < C := by
    unfold C
    linarith only [Y t v,b,q]
  have I := Branch.constant (convex_closedBall a D).isPreconnected (mem_closedBall_self g.le) y d
    (fun t v ↦ (j.ana t (W v)).continuousAt)
    (fun _ v ↦ j.simple_root (Nat.succ_pos n) (W v))
    (fun t v ↦ j.ends t (W v)) H Z (e.good (by unfold C; linarith) (by unfold B; linarith))
  have o := norm_pos_iff.mpr (show f x ≠ 0 from j.simple_root (Nat.succ_pos _) (W y))
  have m := j.ends x (W y)
  refine ⟨o,m,?_,?_,?_⟩
  · linarith only [(I.weight o d).1,Y x y,b,p]
  · exact (I.last_small o d m).trans (mul_le_mul_of_nonneg_right
      (by linarith only [Y x y,b]) o.le)
  intro i m
  exact (mul_le_mul_of_nonneg_right (show Q ≤ 8000*C by unfold C;linarith) o.le).trans
    (I.earlier i m)

public theorem step (l : 1 ≤ L) (b : 1 ≤ A) :
    ∃ T : ℝ, A ≤ T ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, Q ≤ B ∧
      ∀ {a c z : ℂ} {n : ℕ} {D : ℝ}, c ∉ attracting → 0 < D → dist a c ≤ L*D →
      clear a (8*D) (n+1) → Mark a z n A B →
      ∀ x ∈ closedBall a D, ∃ u, Mark x u n T Q := by
  obtain ⟨T,t,H⟩ := followed l b
  refine ⟨T,t,?_⟩
  intro Q q
  obtain ⟨B,d,F⟩ := H Q q
  refine ⟨B,d,?_⟩
  intro a c z n D s g w h e x y
  obtain ⟨f,j,rfl⟩ := moving h le_rfl e.ends (by positivity)
  exact ⟨_,F s g w j e x y⟩

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
