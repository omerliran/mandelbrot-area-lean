module

public import MandelbrotArea.SurgeryFlightWindowWeak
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
# Only finitely many strong labels remain after opening a hole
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

public theorem finite (a : 1 ≤ A) (b : 1 ≤ B) (p : 0 < δ) (v : 0 < η) (u : η ≤ 1) :
    ∃ (μ θ : ℝ) (M : ℕ), 0 < μ ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c x : ℂ} {k : ℕ} {r R : ℝ}, Source c k r R A B δ →
        ball x (η*R) ⊆ ball c (R/128) →
        ∃ z : ℂ, ball z (θ*R) ⊆ ball x (η*R) ∧ ∃ I : Finset ℕ, I.card ≤ M ∧
          (∀ i ∈ I, Marked c k r μ i) ∧ (∀ i < k, i ∉ I → Avoid c k i (ball z (θ*R))) := by
  obtain ⟨ε,e,H⟩ := hole a b p (half_pos v) (by linarith only [u])
  obtain ⟨M,F⟩ := Sweep.count b (show (1:ℝ) ≤ 4 by norm_num) (show 0 < ε/4 by positivity)
  let θ := min (η/2) (ε/256)
  have t : 0 < θ := by unfold θ; positivity
  have q : θ ≤ η/2 := min_le_left _ _
  have y : θ ≤ ε/256 := min_le_right _ _
  refine ⟨ε/4,θ,M,by positivity,t,by linarith only [q,u],?_⟩
  intro c x k r R Ω m
  obtain ⟨z,d,W⟩ := H Ω (m (mem_ball_self (mul_pos v Ω.clear.pos)))
  have Y := refine_ball d Ω.clear.pos q
  let I := (Finset.range k).filter (Marked c k r (ε/4))
  have J : ∀ i ∈ I, Marked c k r (ε/4) i := fun i g ↦ (Finset.mem_filter.mp g).2
  refine ⟨z,Y,I,F Ω.returns Ω.shield ?_,J,?_⟩
  · intro i l
    obtain ⟨h,f,g⟩ := J _ l
    exact ⟨h.le,by rw [Ω.final]; exact f,g⟩
  intro i l f
  exact Ω.rest e t (by linarith only [y]) (Y.trans m) W l
    (fun j ↦ f (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,j⟩))

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
