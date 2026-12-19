module

public import MandelbrotArea.SurgeryFlightInteriorProtected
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
# Every weak visit produces an initial tower with a long common waiting time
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

public theorem long (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A) :
    ∃ τ ε S : ℝ, ∃ L : ℕ, 0 < τ ∧ τ ≤ 1/128 ∧ 0 < ε ∧ 1 ≤ S ∧ 1 ≤ L ∧
      ∀ u : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k i : ℕ} {r R δ : ℝ},
      Source c k r R A B δ → i ≤ k → ‖critical i c‖ ≤ T*r → ‖dyn c (i+1)‖ ≤ θ →
      ∃ j < i, (u+1)*(j+1) ≤ (k+1)/L ∧ ε ≤ ‖dyn c (j+1)‖ ∧ ‖critical j c‖ ≤ S*r ∧
        Protected c j ((k+1)/L) (ball c (τ*R)) := by
  obtain ⟨γ,ε,S,M,w,d,s,m,H⟩ := marker b t a
  let τ := min (1/128) (min γ 1/(64*(2*(S+1))^2))
  have y : 0 < τ := by unfold τ; positivity
  have z : τ ≤ 1/128 := min_le_left _ _
  have v : 64*τ*(2*(S+1))^2 ≤ min γ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 64*(2*(S+1))^2)).mp
      (show τ ≤ min γ 1/(64*(2*(S+1))^2) from min_le_right _ _)]
  have P : 0 < 2*M := by omega
  refine ⟨τ,ε,S,2*M,y,z,d,s,P,?_⟩
  intro u
  obtain ⟨θ,q,F⟩ := H ((2*M)*(u+1))
  refine ⟨θ,q,?_⟩
  intro c k i r R δ Ω l g h
  obtain ⟨j,J,G,C,D,V⟩ := F Ω l g h
  let N := (k+1)/(2*M)
  have W : (u+1)*(j+1) ≤ N := by
    rw [Nat.add_mul,Nat.mul_assoc] at G
    exact (Nat.le_div_iff_mul_le P).mpr (by rw [Nat.mul_comm]; omega)
  have Y : j+1 ≤ N := (Nat.le_mul_of_pos_left _ (Nat.succ_pos u)).trans W
  have X : 2*M*N ≤ k+1 := Nat.mul_div_le _ _
  have Z : M*(N+j+1) ≤ k+1 := by
    have B := Nat.mul_le_mul_left M (show N+j+1 ≤ 2*N by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm M 2] at B
    exact B.trans X
  have A₀ := (Nat.mul_le_mul_right _ m).trans Z
  refine ⟨j,J,W,C,D,protect Ω s D (by omega) z (min_le_right _ _) v ?_⟩
  intro p r₀ h₀
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)).trans
    (V (p+j) ((Nat.mul_le_mul_left M (by omega)).trans Z) (by omega))

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
