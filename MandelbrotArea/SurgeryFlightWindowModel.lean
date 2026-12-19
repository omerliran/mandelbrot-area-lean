module

public import MandelbrotArea.SurgeryFlightWindowControl
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# A small univalent disk controls the rescaled critical return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightWindow

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk
open Gap.ContactsAtScale
open TerminalPacking
open QuadTransfer.Bands.Test.Flight
variable {a₀ b₁ β₀ d₀ : ℝ}

open Rescaling.Span.Powers

public lemma Source.square_error (Ω : Source c n r R A B δ)
    (d : 384*A*‖z‖^2 ≤ ε) (j : ε ≤ 1) :
    ‖dyn c n * (quad c)^[n+1] (critical n c*z) - (model n c*z)^2 - model n c‖ ≤
      ε*‖model n c*z‖^2 ∧
    ‖mulAt c (critical n c*z) (n+1)-2*(model n c*z)‖ ≤ 2*ε*‖model n c*z‖ := by
  have q := Ω.clear.pos
  have g : 3*dist (quad c (critical n c*z)) c ≤ ε*(R/128) := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow,norm_mul,mul_pow,Ω.final,← Ω.scale]
    linarith only [mul_le_mul_of_nonneg_right d q.le]
  obtain ⟨a,e⟩ := Ω.control.square
    (by linarith only [q,g,mul_le_mul_of_nonneg_right j q.le]) g
  rw [← mul_assoc (dyn c n),← model] at e
  rw [← mul_assoc (dyn c n) (critical n c),← model] at a
  exact ⟨a,e⟩

public lemma Source.model (Ω : Source c n r R A B δ)
    (d : 384*A*‖z‖^2 ≤ ε) (j : ε ≤ 1) :
    ∃ y : ℂ, critical n c*y = (quad c)^[n+1] (critical n c*z) ∧
      ‖y - (1 + Powers.model n c*z^2)‖ ≤ ε*‖Powers.model n c‖*‖z‖^2 ∧
      ‖mulAt c (critical n c*z) (n+1)-2*(Powers.model n c*z)‖ ≤
        2*ε*‖Powers.model n c*z‖ := by
  obtain ⟨a,f⟩ := Ω.square_error d j
  let y := (quad c)^[n+1] (critical n c*z)/critical n c
  have i : critical n c*y = (quad c)^[n+1] (critical n c*z) :=
    mul_div_cancel₀ _ (Ω.returns.no_center n)
  refine ⟨y,i,?_,f⟩
  have e : 0 < ‖Powers.model n c‖ :=
    norm_pos_iff.mpr (mul_ne_zero (Ω.returns.nonzero n) (Ω.returns.no_center n))
  rw [← i,← mul_assoc,← Powers.model,show Powers.model n c*y-(Powers.model n c*z)^2-Powers.model n c =
    Powers.model n c*(y-(1+Powers.model n c*z^2)) by ring,norm_mul,norm_mul] at a
  apply le_of_mul_le_mul_left _ e
  linarith only [a]

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
