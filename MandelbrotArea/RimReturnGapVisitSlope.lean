module

public import MandelbrotArea.RimReturnGapVisitTransfer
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
# Control of an orbit difference at two separated radii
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem Hit.transfer (h : Hit c n i R g v) (u : Hit c n j r F w)
    (l : i < j) (q : 2*r ≤ R) :
    ‖dyn c n‖ * ‖dyn c (j-i)‖ ≤ 16*‖dyn c (n-i)‖*‖dyn c j‖ ∧
    dist (critical (j-i) c) (critical (n-i) c) * ‖dyn c n‖ ≤ 2*R*‖dyn c (n-i)‖ := by
  obtain ⟨x,e,t,d⟩ := h.matching u l
  have K := u.interior
  have p := h.chart.pos
  have z : ‖x‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [d,K,q]
  obtain ⟨A,B⟩ := half h.chart.ana h.chart.inj z
  have a := h.norm h.prior.le origin h.base
  have b := h.norm l.le e t
  rw [t,h.base] at B
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_right A (mul_nonneg (norm_nonneg (dyn c n))
      (norm_nonneg (dyn c j))),congrArg (fun z ↦ z*‖dyn c j‖) a,
      congrArg (fun z ↦ z*‖dyn c n‖) b]
  linarith only [a,mul_le_mul_of_nonneg_right B (norm_nonneg (dyn c n))]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
