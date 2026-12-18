module

public import MandelbrotArea.RimReturnGapRingCircle
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# An absolute injectivity radius from a gap in the terminal roots alone
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Empty (c : ℂ) (q : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  first : ∃ y ∈ closedBall c R, (quad c)^[q] y = 0
  earlier : ∀ i < q, ∀ z ∈ ball c (2*R), (quad c)^[i] z ≠ 0
  rim : ∀ z ∈ ball c (2*R), (quad c)^[q] z = 0 → dist z c ≤ R/2

public lemma Empty.control (h : Empty c q R) {N : ℕ}
    (v : Capacity 1 (Rigidity.safe (1/2)) N) (l : i < q) (m : y ∈ closedBall c R) :
    ‖(quad c)^[i] y‖ ≤ Contacts.lift 2 N ^ 2 * ‖(quad c)^[i] c‖ := by
  obtain ⟨x,u,e⟩ := h.first
  have t := h.pos
  have s : closedBall c R ⊆ ball c (2*R) := closedBall_subset_ball (by linarith)
  let a := -((quad c)^[i] x)
  have p : a ≠ 0 := neg_ne_zero.mpr (h.earlier _ l _ (s u))
  let F (z : ℂ) := (quad c)^[i] z / a
  have b : AnalyticOnNhd ℂ F univ := fun _ w ↦ (iterate_entire c i _ w).div_const
  have d (z) (w : z ∈ ball c (2*R)) : F z ≠ 0 := div_ne_zero (h.earlier _ l _ w) p
  have o (z) (k : z ∈ sphere c R) : Omits F z ((1/2)*R) := by
    have K : ball z ((1/2)*R) ⊆ ball c (2*R) := ball_subset_ball' (by
      rw [mem_sphere.mp k];linarith)
    refine ⟨b.mono (subset_univ _),fun _ w ↦ d _ (K w),?_⟩
    intro w g r
    have X : (quad c)^[i] w = -((quad c)^[i] x) := (div_eq_one_iff_eq p).mp r
    have J : (quad c)^[i+1] w = (quad c)^[i+1] x := by
      rw [iterate_succ_apply',iterate_succ_apply',X,quad,quad,neg_sq]
    have U := h.rim _ (K g) ((Coupled.after J l).trans e)
    linarith only [U,mem_ball.mp g,dist_triangle_left z c w,mem_sphere.mp k]
  have J := both v t (b.mono (subset_univ _)) (fun _ w ↦ d _ (s w)) o u
    (by unfold F a;rw [div_neg,div_self (h.earlier i l _ (s u)),norm_neg,norm_one]) m
  unfold F at J
  rwa [norm_div,norm_div,← mul_div_assoc,div_le_div_iff_of_pos_right (norm_pos_iff.mpr p)] at J

public theorem injective :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {q : ℕ} {R : ℝ}, Empty c q R →
      InjOn ((quad c)^[q]) (ball c (R/K)) := by
  obtain ⟨N,V⟩ := capacity 1 (Rigidity.safe_pos (by norm_num : (0:ℝ) < 1/2))
  have p := one_le_pow₀ (lift_one (by norm_num : (1:ℝ) ≤ 2) N) (n:=2)
  refine ⟨4*Contacts.lift 2 N^2,one_le_mul_of_one_le_of_one_le (by norm_num) p,?_⟩
  intro c q R h
  exact inject_of_moduli h.pos p (fun _ l ↦ h.earlier _ l _
    (mem_ball_self (mul_pos (by norm_num) h.pos)))
    (fun _ l _ m ↦ h.control V l (ball_subset_closedBall m))

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
