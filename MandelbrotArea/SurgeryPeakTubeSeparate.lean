module

public import MandelbrotArea.SurgeryPeakTubeBlocked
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
# The two critical-value displacements differ by an arbitrary factor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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

public theorem separate (s : c ∈ exceptional) (h : Rescaling.Two c w n B i j k)
    (p : 4096*‖critical j c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1)
    (t : 4096*‖critical n c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1) :
    B^2*sqsize c w j < 32*‖critical j c‖^2 := by
  by_contra! e
  apply blocked s h p t
  apply h.tail.univalent.mono (ball_subset_ball' ?_)
  rw [square_distance]
  have L : 16 ≤ B^2 := by nlinarith only [h.big]
  linarith only [mul_le_mul_of_nonneg_right L h.radius_pos.le,
    e,sq_nonneg ‖critical j c‖]

public theorem smaller (s : c ∈ exceptional) (h : Rescaling.Two c w n B i j k)
    (p : 4096*‖critical j c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1)
    (t : 4096*‖critical n c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1) :
    sqsize c w j ≤ ‖critical j c‖^2 := by
  have L : 32 ≤ B^2 := by nlinarith only [h.big]
  linarith only [mul_le_mul_of_nonneg_right L h.radius_pos.le,separate s h p t]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
