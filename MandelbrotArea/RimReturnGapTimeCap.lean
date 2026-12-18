module

public import MandelbrotArea.RimReturnGapTimeLanding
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
# Every visit interval inherits two-sided derivative bounds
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Lower.floor (b : Lower c n T K D) (l : k+i ≤ n+1)
    (z : (quad c)^[k] y = 0) (E : (quad c)^[i] x = y)
    (x₀ : ‖x‖ ≤ T*‖critical n c‖) (y₀ : ‖y‖ ≤ T*‖critical n c‖) :
    1 ≤ D*‖mulAt c x i‖ := by
  simpa only [Finset.card_empty,pow_zero] using
    b (I:=∅) l z E x₀ y₀ (by simp)

public lemma split (c x : ℂ) (u : i ≤ j) :
    ‖mulAt c x j‖ = ‖mulAt c ((quad c)^[i] x) (j-i)‖ * ‖mulAt c x i‖ := by
  have H := NeutralCycle.weight_add c x (j-i) i
  rw [Nat.sub_add_cancel u] at H
  rw [H,norm_mul];rfl

public theorem Lower.piece (b : Lower c n T K D) (l : k+q ≤ n+1)
    (z : (quad c)^[k] y = 0) (E : (quad c)^[q] x = y)
    (x₀ : ‖x‖ ≤ T*‖critical n c‖) (y₀ : ‖y‖ ≤ T*‖critical n c‖)
    (u : i ≤ j) (v : j ≤ q) (w : ‖(quad c)^[i] x‖ ≤ T*‖critical n c‖)
    (r : ‖(quad c)^[j] x‖ ≤ T*‖critical n c‖) :
    ‖mulAt c ((quad c)^[i] x) (j-i)‖ ≤ D^2*‖mulAt c x q‖ := by
  have U : (quad c)^[k+(q-i)] ((quad c)^[i] x) = 0 := by
    rw [iterate_add_apply (quad c) k,← iterate_add_apply (quad c) (q-i),Nat.sub_add_cancel (u.trans v),E,z]
  have V : (quad c)^[q-j] ((quad c)^[j] x) = y := by
    rwa [← iterate_add_apply,Nat.sub_add_cancel v]
  have F := Lower.floor b (i:=i) (by omega) U rfl x₀ w
  have G := Lower.floor b (by omega) z V r y₀
  rw [split c x v,split c x u]
  have X := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le F G) (norm_nonneg (mulAt c ((quad c)^[i] x) (j-i)))
  linarith only [X]

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
