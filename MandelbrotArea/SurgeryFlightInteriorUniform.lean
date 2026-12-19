module

public import MandelbrotArea.SurgeryFlightInteriorLong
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
# Weak visits on a shielded scale force a long return bound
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

/-- The terminal derivative is unrestricted. All constants, including the
length fraction and the source radius, are chosen before the requested
ratio of waiting time to tower height. -/
public theorem uniform (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α ε S : ℝ, ∃ L : ℕ, 0 < α ∧ 0 < ε ∧ 1 ≤ S ∧ 1 ≤ L ∧
      ∀ u : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k i : ℕ},
      InfiniteReturns c → Shielded c k B → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
      ∃ j < i, (u+1)*(j+1) ≤ (k+1)/L ∧
        ε ≤ ‖dyn c (j+1)‖ ∧ ‖critical j c‖ ≤ S*‖critical k c‖ ∧
        ClearDisk c k (α*‖critical k c‖^2) ∧
        Protected c j ((k+1)/L) (ball c (α*‖critical k c‖^2)) := by
  obtain ⟨A,a,V⟩ := FlightWindow.source b
  obtain ⟨τ,ε,S,L,p,q,d,g,y,H⟩ := long b t a
  refine ⟨τ/A,ε,S,L,by positivity,d,g,y,?_⟩
  intro u
  obtain ⟨θ,z,F⟩ := H u
  refine ⟨θ,z,?_⟩
  intro c k i s h l w v
  have Ω := V s h (norm_nonneg _)
  obtain ⟨j,J,m,f,x,D⟩ := F Ω l w v
  rw [div_mul_eq_mul_div]
  refine ⟨j,J,m,f,x,?_,?_⟩
  · have r := Ω.clear.pos
    have B : τ*(‖critical k c‖^2/A) ≤ ‖critical k c‖^2/A :=
      mul_le_of_le_one_left r.le (by linarith only [q])
    rw [mul_div_assoc]
    exact ⟨mul_pos p r,Ω.clear.inj.mono (ball_subset_ball B),
      fun i l x m ↦ Ω.clear.avoids i l x (ball_subset_ball B m)⟩
  rw [mul_div_assoc]
  exact D

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
