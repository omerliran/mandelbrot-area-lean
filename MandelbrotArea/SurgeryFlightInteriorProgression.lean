module

public import MandelbrotArea.SurgeryFlightInteriorContinuity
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
# Propagation of a close pair over a bounded number of returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightInterior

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
open FlightWindow
variable {u : ℕ}

public theorem progression (t : 1 ≤ T) (a : 1 ≤ A) (d : 0 < θ) (N : ℕ) :
    ∀ α : ℝ, 0 < α → ∃ γ : ℝ, 0 < γ ∧
      ∀ {c : ℂ} {k i j : ℕ} {r R B δ : ℝ},
      Source c k r R A B δ → i ≤ j → j < k →
      θ ≤ ‖dyn c (i+1)‖ → ‖critical j c‖ ≤ T*r →
      dist (critical (i+1) c) (critical (j+1) c) < γ*r^2 →
      ∀ m ≤ N, dist (critical (j+m*(j-i)+1) c) (critical (j+1) c) < α*r^2 := by
  induction N with
  | zero =>
    intro α p
    refine ⟨1,one_pos,?_⟩
    intro c k i j r R B δ Ω _ _ _ _ _ m l
    simpa [Nat.eq_zero_of_le_zero l] using mul_pos p (sq_pos_of_pos Ω.pos)
  | succ N ih =>
    intro α p
    obtain ⟨γ,v,H⟩ := FlightInterior.continuity t a d p
    obtain ⟨η,u,K⟩ := ih (γ/2) (by positivity)
    refine ⟨min η (γ/2),by positivity,?_⟩
    intro c k i j r R B δ Ω m l g h z q b
    cases q with
    | zero => simpa using mul_pos p (sq_pos_of_pos Ω.pos)
    | succ q =>
      have W := K Ω m l g h
        (z.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r))) q
        (Nat.le_of_succ_le_succ b)
      have D : dist (critical (j+q*(j-i)+1) c) (critical (i+1) c) < γ*r^2 := by
        linarith only [W,z.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r)),
          dist_triangle_right (critical (j+q*(j-i)+1) c) (critical (i+1) c) (critical (j+1) c)]
      have E := H Ω m l g h D
      rw [critical_eq,← iterate_add_apply,← critical_eq,
        show j-i+(j+q*(j-i)+1) = j+(q+1)*(j-i)+1 by rw [Nat.succ_mul]; omega] at E
      exact E

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
