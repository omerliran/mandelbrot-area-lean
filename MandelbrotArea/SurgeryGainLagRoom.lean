module

public import MandelbrotArea.SurgeryGainLagFall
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
# Uniform bounds for any fixed number of iterates after the clear parameter interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace GainLag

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
open LastDisk
open Margins

public theorem room (s : c ∈ exceptional) (p : 0 < δ) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n : ℕ} {d : ℝ}, 2 ≤ n → 0 < d →
      Schottky.clear c ((1+2*δ)*d) n → ∀ j ≤ n+N, 0 < j →
      ∀ z ∈ ball c ((1+δ)*d), ‖critical j z‖ ≤ B := by
  induction N with
  | zero =>
    obtain ⟨B,_,G⟩ := short_bound s p
    obtain ⟨C,_,F⟩ := after_bound s p 0
    refine ⟨max (max 1 B) C,(le_max_left _ _).trans (le_max_left _ _),?_⟩
    intro n d l u t j k a z v
    rcases k.eq_or_lt with rfl|r
    · exact (F l u t _ v).trans (le_max_right _ _)
    exact (G u t a r _ v).trans ((le_max_right _ _).trans (le_max_left _ _))
  | succ N ih =>
    obtain ⟨B,h,G⟩ := ih
    obtain ⟨C,_,F⟩ := after_bound s p (N+1)
    refine ⟨max B C,h.trans (le_max_left _ _),?_⟩
    intro n d l u t j k a z v
    rcases k.eq_or_lt with rfl|r
    · exact (F l u t _ v).trans (le_max_right _ _)
    exact (G l u t _ (by omega) a _ v).trans (le_max_left _ _)

end GainLag

end
end MandelbrotArea.Periods.Surgery
