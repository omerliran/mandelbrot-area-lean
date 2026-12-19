module

public import MandelbrotArea.SurgeryFlightWindowImage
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
# A uniform hole in the terminal image of every smaller disk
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

public theorem hole (a : 1 ≤ A) (b : 1 ≤ B) (p : 0 < δ) (v : 0 < η) (u : η ≤ 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c x : ℂ} {k : ℕ} {r R : ℝ},
      Source c k r R A B δ → x ∈ ball c (R/128) →
      ∃ z ∈ ball x (η*R), ∀ i ≤ k, ε*r < dist (critical i c) ((quad c)^[k] z) := by
  let T := η*δ/(256*A)
  have t : 0 < T := by unfold T; positivity
  obtain ⟨ε,e,H⟩ := Sweep.hole b (show (1:ℝ) ≤ 2 by norm_num) t
  refine ⟨ε,e,?_⟩
  intro c x k r R Ω m
  obtain ⟨d,h,F⟩ := H Ω.returns Ω.shield
    (show ‖(quad c)^[k] x‖ ≤ 2*‖critical k c‖ by rw [Ω.final]; exact Ω.terminal m)
  rw [Ω.final] at h
  simp only [Ω.final] at F
  have w := Ω.pos
  have q := (mul_pos t w).le.trans h.1
  let y := (quad c)^[k] x+(d:ℂ)
  have D : dist y ((quad c)^[k] x) = d := by
    rw [dist_eq_norm,show y = _ from rfl,add_sub_cancel_left,Complex.norm_real,
      Real.norm_of_nonneg q]
  obtain ⟨z,j,E⟩ := Ω.cover le_rfl (by rw [Ω.final]; linarith only [w]) Ω.slope m v u p
    (show 128*A*(2*T) ≤ η*δ by unfold T; exact le_of_eq (by field_simp;norm_num))
    (mem_closedBall.mpr (D.trans_le h.2))
  refine ⟨z,j,?_⟩
  intro i l
  rw [E]
  apply (F i l).trans_le
  rw [← D]
  exact abs_dist_sub_le (critical i c) y ((quad c)^[k] x)

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
