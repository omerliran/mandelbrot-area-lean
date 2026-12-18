module

public import MandelbrotArea.RimReturnGapRigidMinimum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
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
# A small derivative and a small radial overshoot at every first entry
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def loss (T : ℝ) := T*(4*(T+32*T^2))*price

public lemma loss_pos (p : 1 ≤ T) : 0 < loss T := by
  have := price_pos
  unfold loss; positivity

public lemma Marked.enter (h : Marked c y k L T) (t : 1 ≤ T)
    (s : InfiniteReturns c) (p : 0 < L)
    (e : Excluded c δ A) (q : 0 < ε) (o : T ≤ A*ε)
    (l : i < k) (u : ‖(quad c)^[i] y‖ ≤ R)
    (v : ∀ j < i, R ≤ ‖(quad c)^[j] y‖)
    (w : ∀ j < k, R ≤ 12*‖(quad c)^[j] y‖)
    (b : 0 < R) (a : R ≤ 2*T*L) (z : R < δ) :
    ‖dyn c i‖*L ≤ ε ∧ R-‖(quad c)^[i] y‖ ≤ loss T*ε*L := by
  have F : A < ‖mulAt c ((quad c)^[i] y) (k-i)‖ := by
    by_contra! j
    apply e (Nat.sub_pos_of_lt l) (u.trans_lt z)
    refine ⟨suffix_point h.root l.le,?_,j⟩
    intro d m
    rw [← iterate_add_apply]
    exact u.trans (w _ (by omega))
  have N : ‖dyn c i‖*L ≤ ε := by
    apply le_of_mul_le_mul_left _ ((pos_of_mul_pos_left ((one_pos.trans_le t).trans_le o) q.le).trans F)
    linarith only [h.finish i l.le,o,mul_le_mul_of_nonneg_right F.le q.le]
  refine ⟨N,?_⟩
  rcases u.eq_or_lt with d|d
  · rw [d,sub_self]
    have := loss_pos t
    positivity
  have U (j) (g : j < i) :
      R ≤ ‖(quad c)^[j] y‖ ∧ R-‖(quad c)^[i] y‖ ≤
        dist ((quad c)^[j] y) ((quad c)^[i] y) := by
    have X := dist_triangle ((quad c)^[j] y) ((quad c)^[i] y) 0
    rw [dist_zero_right,dist_zero_right] at X
    exact ⟨v j g,by linarith only [v j g,X]⟩
  have G := Gap.derivative (no_short s _) (sub_pos.mpr d) b (by linarith only [b]) rfl U
  have B : ‖mulAt c y i‖*L ≤ T*ε := by
    linarith only [mul_le_mul_of_nonneg_left N (zero_le_one.trans t),
      mul_le_mul_of_nonneg_right (h.portion i l.le) p.le]
  have V : 4*(dist y c+8*R^2) ≤ 4*(T+32*T^2)*L^2 := by
    linarith only [h.near,pow_le_pow_left₀ b.le a 2]
  have J := price_pos
  unfold loss
  linarith only [G,mul_le_mul_of_nonneg_right V (mul_nonneg (norm_nonneg (mulAt c y i)) J.le),
    mul_le_mul_of_nonneg_right B (show 0 ≤ 4*(T+32*T^2)*L*price by positivity)]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
