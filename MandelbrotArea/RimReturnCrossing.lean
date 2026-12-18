module

public import MandelbrotArea.RimReturnGap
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
# Every marked orbit crosses every fixed annulus above a wide pullback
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

/-- Any point of a wide connected pullback must have entered the prescribed
radial interval before the final step. The marked point may vary freely. -/
public theorem Missing.crosses (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (p : 0 < κ) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m S}, 0 < R → R < δ → IsPreconnected S →
      MapsTo ((quad c)^[m]) S (closedBall 0 R) → (∃ y ∈ S, dist y c ≤ (C*R)^2) →
      ¬Narrow S (κ*R^2) → ∀ x ∈ S, ∃ j < m,
        A*R < ‖(quad c)^[j] x‖ ∧ ‖(quad c)^[j] x‖ < B*R := by
  let D := (A+B)/2
  let r := (1+A/D)/2
  have z := zero_lt_one.trans t
  have v : A < D := by unfold D;linarith only [u]
  have q := z.trans v
  have b : A/D < 1 := (div_lt_one q).mpr v
  have d : A/D < r := by unfold r;linarith only [b]
  have e : r < 1 := by unfold r;linarith only [b]
  have h : 1 < B/D := (one_lt_div q).mpr (by unfold D;linarith only [u])
  obtain ⟨δ,w,H⟩ := a.gap s h (by positivity) d e (le_max_left _ (|C|/D))
    (show 0 < κ/D^2 by positivity)
  refine ⟨δ/D,by positivity,?_⟩
  intro R m S y g k f j c₀ x l
  obtain ⟨Y,M,V⟩ := j
  by_contra! n
  apply c₀
  have α : D*R < δ := by rw [mul_comm];exact (lt_div_iff₀ q).mp g
  have β : R < r*(D*R) := by
    have G := (div_lt_iff₀ q).mp d
    rw [← mul_assoc]
    exact lt_mul_of_one_lt_left y (t.trans G)
  rw [show κ*R^2 = κ/D^2 * (D*R)^2 by field_simp]
  apply H (by positivity) α k l (f.mono_right (closedBall_subset_ball β))
  · intro i t
    rw [← mul_assoc,div_mul_cancel₀ _ q.ne',← mul_assoc,div_mul_cancel₀ _ q.ne']
    exact (le_or_gt _ _).imp_right (n _ t)
  refine ⟨Y,M,V.trans ?_⟩
  rw [mul_pow C,← sq_abs C,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ q).mp (le_max_right _ _)) y.le

public theorem Missing.wide (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (p : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m S}, 0 < R → R < δ → Wide c R τ m S →
      ∀ x ∈ S, ∃ j < m, A*R < ‖(quad c)^[j] x‖ ∧ ‖(quad c)^[j] x‖ < B*R := by
  obtain ⟨δ,z,h⟩ := a.crosses s t u p 1
  refine ⟨δ,z,?_⟩
  intro R m S o d w
  obtain ⟨y,k,q⟩ := w.2.2.2
  exact h o d w.1 (w.2.2.1.mono_right ball_subset_closedBall) ⟨c,w.2.1,by rw [dist_self];positivity⟩
    (fun n ↦ q.not_ge (n y k c w.2.1).le)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
