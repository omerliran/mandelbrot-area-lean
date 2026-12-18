module

public import MandelbrotArea.RimReturnGapCoupledLateInject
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
# One preimage with a controlled discrepancy at all prefix times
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

public structure Mark (c y : ℂ) (k : ℕ) (L A : ℝ) : Prop where
  root : (quad c)^[k] y = 0
  close : dist y c ≤ A*L^2
  along : ∀ i ≤ k, ‖mulAt c ((quad c)^[i] y) (k-i)‖ *
    dist ((quad c)^[i] y) (critical i c) ≤ A*L

public theorem marked (p : 0 < η) (q : η < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ},
      c ∉ attracting → Guided c n k L η → ∃ y, Mark c y k L A := by
  let A := 1+Rotor.reach η+Rotor.reach η*Rotor.barrier η
  have e : 0 < Rotor.reach η := by unfold Rotor.reach; positivity
  have d : 0 < Rotor.barrier η := by
    have := one_pos.trans_le (stretch_one p q)
    unfold Rotor.barrier
    positivity
  have C := mul_pos e d
  refine ⟨A,by unfold A;linarith only [e,C],?_⟩
  intro c k n L s h
  obtain ⟨y,z,F⟩ := Rotor.marking h (fun _ _ w ↦ s (mem_iUnion.mpr ⟨_,w⟩))
  refine ⟨y,z,?_,?_⟩
  · have m := (F 0 (Nat.zero_le _)).1
    have D : ‖dyn c 0‖ = 1 := by simp [dyn,orbit]
    rw [D,mul_one,critical_eq,iterate_zero_apply,iterate_zero_apply] at m
    exact m.trans (mul_le_mul_of_nonneg_right (by unfold A;linarith only [C]) (sq_nonneg _))
  intro i l
  have t := Rotor.mark_slope h l (F _ l).2.1 (F _ le_rfl).2.2
  have b := mul_le_mul_of_nonneg_left (F _ l).1
    (norm_nonneg (mulAt c ((quad c)^[i] y) (k-i)))
  unfold A
  linarith only [b,mul_le_mul_of_nonneg_left t (mul_pos e h.pos).le,
    mul_pos C h.pos,mul_pos e h.pos,h.pos]

public lemma Mark.distance (m : Mark c y k L A) (h : Guided c n k L η)
    (b : 1 ≤ A) (l : i ≤ k) (e : (quad c)^[i] z = 0) :
    dist y c ≤ 4*A*dist z c := by
  linarith only [m.close,mul_le_mul_of_nonneg_left (h.safe (l.trans_lt h.short) e)
    (zero_le_one.trans b)]

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
