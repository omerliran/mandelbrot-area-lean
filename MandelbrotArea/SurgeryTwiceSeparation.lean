module

public import MandelbrotArea.SurgeryTwiceLevel
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# All complementary precritical points stay away from the shifted value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Twice

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Windows Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public theorem separation (δ : ℝ) (q : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c H m}, Window c H m δ q → ∀ z, Earlier c m z →
      dist (critical (period H) c) c ≤ L*dist (critical (period H) c) z := by
  obtain ⟨K,k,u⟩ := FiniteSheet.lower q (10/δ) (le_refl 1)
  refine ⟨K+1,by linarith only [k],?_⟩
  intro c H m s z v
  obtain ⟨F,f,b,x,y⟩ := s.level v
  let d := dist c (central H).val
  let D := δ*d/10
  have p := s.pos
  have e : 0 < d := center_dist_pos s.outside H
  have l : 0 < D := by unfold D;positivity
  have j : ball c (2*D) ⊆ ball c (d/2) := by
    apply ball_subset_ball
    unfold D
    linarith only [mul_le_mul_of_nonneg_right s.small e.le,e]
  have h : Omits F c (2*D) := ⟨b.ana.mono j,fun _ t ↦ b.nz _ (j t),fun _ t ↦ b.ne _ (j t)⟩
  have A : (central H).val ∈ closedBall c d := by rw [mem_closedBall,dist_comm]
  have t := u f h l (by unfold D d; linarith only [mul_pos p (center_dist_pos s.outside H)])
    (by unfold D; field_simp; exact le_rfl) A (by rw [x,norm_one,one_mul])
  have r : dist z c ≤ K*dist (critical (period H) c) z := by
    rw [dist_comm (critical _ _),dist_eq_norm,dist_eq_norm,← y,norm_mul,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) t
  linarith only [r, dist_triangle (critical (period H) c) z c]

end Twice

end
end MandelbrotArea.Periods.Surgery
