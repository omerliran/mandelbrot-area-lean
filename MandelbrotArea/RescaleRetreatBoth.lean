module

public import MandelbrotArea.RescaleCrowdLarge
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
# Two chains in a common annulus on one fixed phase scale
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

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public lemma outer (s : c ∉ attracting) (a : 1 ≤ A) (v : ¬Crowd.Bounded c n n A C) :
    ∃ y : ℂ, dist y c = A*‖critical n c‖^2 ∧ C*‖critical n c‖ < ‖(quad c)^[n] y‖ := by
  by_contra! h
  apply v
  intro z m
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have F : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball F.diffContOnCl
    (fun _ e ↦ h _ (mem_sphere.mp (frontier_ball_subset_sphere e)))
    (by rw [closure_ball c (show A*‖critical n c‖^2 ≠ 0 by positivity)];exact m)

public theorem terminal (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      dist y c = A*‖critical n c‖^2 → C*‖critical n c‖ < ‖(quad c)^[n] y‖ →
      LinkedRoots c y n B ε := by
  have g := one_pos.trans_le b
  obtain ⟨C,d,H⟩ := PhaseHull.last b (by linarith only [a] : 1 ≤ 3*A)
    (by positivity : 0 < ε/(4*B)) ((div_le_one (by positivity)).mpr (by linarith only [b,u]))
  refine ⟨C,d,?_⟩
  intro c y n s h V X
  have R := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))
  have D := div_pos R g
  have E : ‖critical n c‖^2/B ≤ dist c y := by
    rw [dist_comm,V]
    exact (div_le_self R.le b).trans (le_mul_of_one_le_left R.le a)
  unfold LinkedRoots
  rw [show dist c y + ‖critical n c‖^2/B = 2*dist c y - (dist c y - ‖critical n c‖^2/B) by ring]
  refine far (mul_pos q D) (sub_nonneg.mpr E)
    (by linarith only [mul_le_mul_of_nonneg_right u D.le]) rfl ?_ ?_
  · intro x W
    rw [sub_sub_cancel,div_le_iff₀' g]
    exact h n le_rfl x W
  intro S _ x P J M U
  have F : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  apply X.not_ge
  apply U _ F _ (by positivity)
  refine H s h rfl ⟨P,x,J.trans (closedBall_subset_closedBall ?_),?_⟩
  · linarith only [dist_comm c y,V]
  intro x e z Z
  rw [show ε/(4*B) * ‖critical n c‖^2 = ε*(‖critical n c‖^2/B)/4 by ring]
  exact M x e z Z

public theorem both (m : ℕ) (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ C R : ℝ, 1 ≤ C ∧ 0 < R ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∈ exceptional → Shielded c n B → m < n → ‖critical n c‖ ≤ R →
      dist y c = A*‖critical n c‖^2 → C*‖critical n c‖ < ‖(quad c)^[n] y‖ →
      LinkedRoots c y n B ε ∧ Linked c y n (n-m) B ε := by
  obtain ⟨K,_,W⟩ := terminal b a q u
  have t : 1 ≤ 3*A := by linarith only [a]
  obtain ⟨γ,R,g,k,d,F⟩ := advance_set m b t (by positivity : 0 < ε/(4*B))
  obtain ⟨C,o,H⟩ := reached b t g k
  have v := one_pos.trans_le scale_one
  let L := 1+C*(256*scaleCost*B^2)
  have l : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨max K L,R,l.trans (le_max_right _ _),d,?_⟩
  intro c y n s h i p V X
  have r := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s.2 n))
  refine ⟨W s.2 h V ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_lt X),?_⟩
  by_contra f
  obtain ⟨S,J,w⟩ := bypass b q u s.2 h (by omega : n-m ≤ n+1)
    ((div_le_self r.le b).trans ((le_mul_of_one_le_left r.le a).trans V.ge)) V.le f
  have D := H s.2 h rfl (F s h rfl p (by omega) (by omega) J) w
  have Y := PhaseTube.shielded_slope s.2 b h
  rw [critical_step] at Y
  have P := dist_triangle ((quad c)^[n] y) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at P
  apply X.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  unfold L
  linarith only [P,D,mul_le_mul_of_nonneg_left Y (show 0 ≤ C*‖critical n c‖ by positivity),
    show 0 ≤ C*‖critical n c‖^2*‖dyn c n‖ by positivity]

/-- Neither the discarded length nor the mesh of the chains affects A. -/
public theorem simultaneous (s : InfiniteReturns c) (f : ¬Ample c) (l : 0 < k)
    (b : 1 ≤ B) (p : 0 < δ) {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n)
    (a : ∀ n, P n → Shielded c n B ∧ (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ᶠ n in atTop, P n ∧ ∃ y : ℂ, dist y c = A*‖critical n c‖^2 ∧
        LinkedRoots c y n B ε ∧ Linked c y n (n-m) B ε := by
  obtain ⟨A,t,G⟩ := Crowd.large s.exceptional_mem f l b p h a
  refine ⟨A,t,?_⟩
  intro m ε q u
  obtain ⟨C,R,j,d,H⟩ := both m b t q u
  apply ((G C j).and_eventually ((shrinking s b d).and (eventually_gt_atTop m))).mono
  rintro n ⟨⟨w,e⟩,r,o⟩
  obtain ⟨y,v,x⟩ := outer s.exceptional_mem.2 t e
  have Y := (a _ w).1
  exact ⟨w,y,v,H s.exceptional_mem Y o (r Y) v x⟩

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
