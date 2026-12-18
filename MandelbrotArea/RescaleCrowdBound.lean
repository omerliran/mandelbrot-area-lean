module

public import MandelbrotArea.RescaleCrowdFixed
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# A normal bound on every prescribed scaled disk in the absence of many branches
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- Scaled disks covering their common enclosing ball. Both radii
are controlled by the same constant, independently of the time. -/
@[expose] public def Many (c : ℂ) (n N : ℕ) (L : ℝ) :=
  ∃ r R : ℝ, ‖critical n c‖^2 ≤ L*r ∧ R ≤ L*‖critical n c‖^2 ∧
    ∃ F : Fin N → ℂ, Disks c n N r R F

public lemma Many.mono (h : Many c n m L) (l : L ≤ K) : Many c n m K := by
  obtain ⟨r,R,a,b,F,w⟩ := h
  exact ⟨r,R,a.trans (mul_le_mul_of_nonneg_right l w.inner.le),
    b.trans (mul_le_mul_of_nonneg_right l (sq_nonneg _)),F,w⟩

/-- Uniform bound after the given number of iterates on the scale at time n. -/
@[expose] public def Bounded (c : ℂ) (n m : ℕ) (A C : ℝ) :=
  ∀ z ∈ closedBall c (A*‖critical n c‖^2), ‖(quad c)^[m] z‖ ≤ C*‖critical n c‖

public theorem one_step (N : ℕ) (b : 1 ≤ B) (a : 1 ≤ A) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → ¬Many c n N L → Bounded c n n A C := by
  have l : 1 ≤ 2*A+2 := by linarith only [a]
  obtain ⟨σ,ε,t,j,q,u,v,y,k⟩ := choice N b l
  have g := one_pos.trans_le b
  let η := ε/(4*B)
  have o : 0 < η := by unfold η;positivity
  have K : η ≤ 1 := (div_le_one (by positivity : 0 < 4*B)).mpr (by linarith only [b,u])
  obtain ⟨C,d,H⟩ := PhaseHull.last b (by linarith only [a] : 1 ≤ 3*A) o K
  let L := max (2*A+2) (1/σ)
  refine ⟨L,max C 1,l.trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro c n s h f z e
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have R := sq_pos_of_pos r
  have F : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) r.le)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball F.diffContOnCl _
    (by rw [closure_ball c (mul_pos (one_pos.trans_le a) R).ne']; exact e :
      z ∈ closure (ball c (A*‖critical n c‖^2)))
  intro w m
  have V := mem_sphere.mp (frontier_ball_subset_sphere m)
  have D := div_pos R g
  have E : ‖critical n c‖^2/B ≤ dist c w := by
    rw [dist_comm,V]
    exact (div_le_self R.le b).trans (le_mul_of_one_le_left R.le a)
  by_contra! X
  apply f
  refine ⟨σ*‖critical n c‖^2,(2*A+2)*‖critical n c‖^2,?_,
    mul_le_mul_of_nonneg_right (le_max_left _ _) R.le,?_⟩
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left R.le ((div_le_iff₀ t).mp (le_max_right _ _))
  apply select s b a le_rfl q t j v y k h _ V.le
  apply transfer s b h q u
  unfold LinkedRoots
  rw [show dist c w + ‖critical n c‖^2/B = 2*dist c w - (dist c w - ‖critical n c‖^2/B) by ring]
  refine far (mul_pos q D) (sub_nonneg.mpr E)
    (by linarith only [mul_le_mul_of_nonneg_right u D.le]) rfl ?_ ?_
  · intro x W
    rw [sub_sub_cancel,div_le_iff₀' g]
    exact h n le_rfl x W
  intro S _ x P J M U
  apply X.not_ge
  apply U _ F _ (mul_pos d r).le
  refine H s h rfl ⟨P,x,J.trans (closedBall_subset_closedBall ?_),?_⟩
  · linarith only [dist_comm c w,V]
  intro x e z Z
  rw [show η * ‖critical n c‖^2 = ε*(‖critical n c‖^2/B)/4 by unfold η;ring]
  exact M x e z Z

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
