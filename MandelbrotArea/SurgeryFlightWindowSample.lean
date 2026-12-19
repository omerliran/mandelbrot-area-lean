module

public import MandelbrotArea.SurgeryFlightWindowModel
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
# Sampling the transfer deficit on arbitrarily shallow strong returns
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

/-- A version of Flight.sample on a smaller disk. There are no minimum
or isolation assumptions on the critical values. -/
public theorem sample (b : 1 ≤ B) (d : 0 < δ) (e : 0 < ε) (j : ε ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {n : ℕ} {F : ℂ → ℂ} {X τ : ℝ},
      InfiniteReturns c → Shielded c n B → δ ≤ ‖dyn c (n+1)‖ →
      η ≤ ‖x‖ → ‖x‖+η ≤ ρ → Budget c 0 F X → 4*X < θ^2*π*τ →
      ∃ z ∈ ball x η, ∃ y w : ℂ,
        ‖y - (1+model n c*z^2)‖ ≤ ε*‖model n c‖*‖z‖^2 ∧
        ‖w - 2*(model n c*z)‖ ≤ 2*ε*‖model n c*z‖ ∧
        Flight.deficit (critical n c^2*F (critical n c*z))
          (w^2*(critical n c^2*F (critical n c*y))) < τ := by
  obtain ⟨A,a,V⟩ := source b
  obtain ⟨L,p,l,H⟩ := FlightWindow.witness b d
  let ρ := min L (ε/(384*A))
  have f : ρ ≤ L := min_le_left _ _
  have g : ρ ≤ ε/(384*A) := min_le_right _ _
  refine ⟨ρ,by unfold ρ; positivity,f.trans l,?_⟩
  intro η q v
  obtain ⟨θ,w,G⟩ := H η q v
  refine ⟨θ,w,?_⟩
  intro c x n F X τ s h y m u t r
  obtain ⟨z,Z,k⟩ := G s h y m (u.trans f) t r
  have M : ‖z‖ ≤ ρ := by
    have W := mem_ball.mp Z
    rw [dist_eq_norm] at W
    linarith only [u,W,norm_sub_norm_le z x]
  have D : 384*A*‖z‖^2 ≤ ε := by
    rw [← le_div_iff₀' (by positivity)]
    exact (show ‖z‖^2 ≤ ‖z‖ by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (M.trans (f.trans l))).trans (M.trans g)
  obtain ⟨v',i,z₀,z₁⟩ := (V s h y).model D j
  refine ⟨z,Z,v',_,z₀,z₁,?_⟩
  rw [i,mul_left_comm]
  exact k

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
