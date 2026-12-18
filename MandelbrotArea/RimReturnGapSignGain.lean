module

public import MandelbrotArea.RimReturnGapSignComparable
import Ray.Analytic.Log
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
# A fixed parameter gain forces many separated annuli of the critical orbit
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

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem spectrum (s : InfiniteReturns c) (f : ¬Ample c)
    (p : 0 < η) (q : η < 1) (d : 0 < δ) (t : 1 ≤ T) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → δ ≤ Contacts.gain c k →
      ∃ I : Finset ℕ, m < I.card ∧ ∀ i ∈ I, i < k ∧
        (∀ j > i, j < k → T*‖critical i c‖ < ‖critical j c‖ ∨
          T*‖critical j c‖ < ‖critical i c‖) ∧
        ∀ {j : ℕ} {z : ℂ}, j < k-i → (quad c)^[j] z = 0 →
          T*‖critical i c‖ < ‖z‖ ∨ T*‖z‖ < ‖critical i c‖ := by
  obtain ⟨A,b,G⟩ := joint p q
  let C := 1+8*A
  have a₀ : 1 ≤ C := by unfold C;linarith only [b]
  have a₁ := one_pos.trans_le a₀
  let B := 1+2/δ
  have b₀ : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have h₀ := one_pos.trans_le t
  have t₀ : 1 ≤ T*C*C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le t a₀) a₀
  filter_upwards [exposed s f b b₀ t₀ m] with k X
  intro n L h u
  have o := s.exceptional_mem.2
  obtain ⟨w,W⟩ := gap_at_gain o (d.trans_le u)
  let a := (central (Contacts.closest c k)).val
  let D := (δ/2)*dist c a
  let r := dist c a + D
  let R := (1+Contacts.gain c k)*dist c a
  have H : 0 < dist c a := proximity_pos o k
  have y : 0 < D := by unfold D;positivity
  have z : r+D ≤ R := by
    unfold r D R
    linarith only [mul_le_mul_of_nonneg_right u H.le]
  have l : r ≤ B*D := by unfold r D B; apply le_of_eq; field_simp;ring
  have j : 0 < R := by unfold r at z;linarith only [H,y,z]
  have V : clear c R k := by
    have U := W.2
    rw [w,Nat.add_sub_cancel] at U
    exact U
  obtain ⟨x,Y,F⟩ := G o h
  obtain ⟨Z,M,rfl⟩ := Punctures.extend V (mem_ball_self j) le_rfl Y.root
  have P := (central_hit (Contacts.closest c k)).hit
  rw [w,Nat.add_sub_cancel] at P
  obtain ⟨I,N,J⟩ := X h Y V M y z l (show dist a c+D ≤ r by rw [dist_comm]) P
  refine ⟨I,N,?_⟩
  intro i m₀
  have m := J i m₀
  change Tracks c (Z c) k C at F
  obtain ⟨U,E⟩ := F i m.1
  refine ⟨m.1,?_,?_⟩
  · intro b d₀ d₁
    obtain ⟨Q,O⟩ := F b d₁
    rcases m.scale V M j d₀ d₁.le with e|e
    · right
      apply lt_of_mul_lt_mul_left _ a₁.le
      linarith only [e,E,mul_le_mul_of_nonneg_left Q (mul_pos h₀ a₁).le]
    left
    apply lt_of_mul_lt_mul_left _ a₁.le
    linarith only [e,O,mul_le_mul_of_nonneg_left U (mul_pos h₀ a₁).le]
  intro b w L W
  rcases m.annulus V M j L W with e|e
  · right
    apply lt_of_mul_lt_mul_left _ a₁.le
    linarith only [e,E,mul_le_mul_of_nonneg_left a₀
      (show 0 ≤ T*C*‖w‖ by positivity)]
  left
  linarith only [e,mul_le_mul_of_nonneg_left U h₀.le,
    mul_le_mul_of_nonneg_left a₀ (show 0 ≤ T*C*‖(quad c)^[i] (Z c)‖ by positivity)]

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
