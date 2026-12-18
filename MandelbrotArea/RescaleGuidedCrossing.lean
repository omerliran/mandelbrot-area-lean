module

public import MandelbrotArea.RescaleCrossingGrowth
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
# All new centers through a guided return force large complementary derivatives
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

open Ramified.Landing.FullPull.Gap

public lemma guide_constants (p : 0 < η) (t : η < 1) :
    1 ≤ 9*Univalent.stretch (1-η) ∧ 1 ≤ 4*Univalent.stretch (1-η)^2 := by
  have h := stretch_one p t
  exact ⟨by linarith only [h],by linarith only [one_le_pow₀ h (n:=2)]⟩

/-- Fix a return, and any cutoff from that return up to the length
of its chart. No assumption on closer centers with intermediate periods
above the cutoff is needed. -/
public theorem guided_unbounded (s : c ∉ attracting) (f : ¬Ample c)
    (p : 0 < δ) (y : 0 < η) (t : η < 1) (k : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ {a : ℂ} {i j m : ℕ} {R b : ℝ} {W : ℂ → ℂ},
      0 < R → clear c R (n+1) → (1+δ)*dist a c ≤ R →
      Guided c m i b η → i ≤ n → n < m → j ≤ n →
      Pull c R (j+1) W → W a = critical i a → K < ‖mulAt c (W c) (j+1)‖ := by
  obtain ⟨d,w⟩ := guide_constants y t
  filter_upwards [unbounded s f p d w k] with n h
  intro a i j m R b W q v e g l o z u X
  obtain ⟨x,J⟩ := g.matching (fun _ _ w ↦ s (mem_iUnion.mpr ⟨_,w⟩))
  have U (x : ℂ) (t : x ∈ zeros c n) :
      ‖critical i c‖^2 ≤ 4*Univalent.stretch (1-η)^2*dist x c := by
    linarith only [guided_square g,mul_le_mul_of_nonneg_right
      (guided_clearance g o x t) (sq_nonneg (Univalent.stretch (1-η)))]
  exact h q v e l z U J.zero J.values u X

public lemma lift_through (u : clear c R (n+1)) (o : a ∈ ball c R)
    (m : j ≤ n) (w : Pull c R j Z) (p : Z a = critical (i+1) a) :
    ∃ W, Pull c R (j+1) W ∧ W a = critical i a ∧
      ∀ x ∈ ball c R, quad x (W x) = Z x := by
  have G : (quad a)^[j+1] (critical i a) = 0 := by
    rw [iterate_succ_apply,show quad a (critical i a) = Z a from p.symm]
    exact w.ends a o
  obtain ⟨W,E,Y⟩ := Punctures.extend u o (Nat.succ_le_succ m) G
  have U := m.trans (Nat.le_succ n)
  have Q : quad a (W a) = Z a := by rw [p,Y];rfl
  exact ⟨W,E,Y,fun _ v ↦ (agreement u o U U E.forward w Q).2 v⟩

/-- The number or location of centers of the same new period is unrestricted. -/
public theorem fast_landing (s : c ∉ attracting) (f : ¬Ample c)
    (p : 0 < δ) (y : 0 < η) (t : η < 1) (k : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ {a : ℂ} {i j m : ℕ} {R b : ℝ},
      0 < R → clear c R (n+1) → (1+δ)*dist a c ≤ R →
      Guided c m i b η → i ≤ n → n < m → j ≤ n →
      critical (i+(j+1)) a = 0 →
      ∃ W, Pull c R (j+1) W ∧ W a = critical i a ∧ K < ‖mulAt c (W c) (j+1)‖ := by
  filter_upwards [guided_unbounded s f p y t k] with n h
  intro a i j m R b V u e g l o z v
  have H : a ∈ ball c R := mem_ball.mpr (lt_of_not_ge fun q ↦ by
    have S := mul_pos p (V.trans_le q)
    linarith only [e,S,q])
  rw [← critical_split] at v
  obtain ⟨W,L,F⟩ := Punctures.extend u H (Nat.succ_le_succ z) v
  exact ⟨W,L,F,h V u e g l o z L F⟩

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
