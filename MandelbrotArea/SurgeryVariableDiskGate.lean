module

public import MandelbrotArea.SurgeryVariableDiskPaceCoverage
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
# A single sufficient factor of improvement in the time-radius quantity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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

public theorem fast_gate (k : 1 ≤ K) (v : 0 ≤ ξ) (w : ξ < 1/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ Pace c n B ξ) → Ample c := by
  obtain ⟨L,D,l,d,F⟩ := fast_period k (show (0:ℝ)<1 from one_pos) v w
  let B := 1/(2*Real.exp (ξ*Real.log L))
  refine ⟨B,by unfold B; positivity,?_⟩
  intro c s h
  have H := small_pace s v (show 1 ≤ L by linarith only [l])
  apply repeated d
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨g,u⟩,e⟩
  obtain ⟨m,t⟩ := H n u
  exact F s e g m t

public theorem low_gate (k : 1 ≤ K) (v : 0 ≤ ξ) (w : ξ < 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, Low c K (n+1) ∧ Pace c n B ξ) → Ample c := by
  obtain ⟨L,D,l,d,F⟩ := low_period k (show (0:ℝ)<1 from one_pos) v w
  let B := 1/(2*Real.exp (ξ*Real.log L))
  refine ⟨B,by unfold B; positivity,?_⟩
  intro c s h
  have H := small_pace s v (show 1 ≤ L by linarith only [l])
  apply repeated d
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨g,u⟩,e⟩
  obtain ⟨m,t⟩ := H n u
  exact F s e g m t

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
