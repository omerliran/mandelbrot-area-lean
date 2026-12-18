module

public import MandelbrotArea.SurgeryRootFloorTravel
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
# Any univalent pullback reaching the critical value must pay for the central disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RootFloor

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

public theorem cross :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x : ℂ} {k : ℕ} {r R M : ℝ} {g : ℂ → ℂ},
      c ∉ attracting → LastDisk.Clear c k r → 0 < M → (∀ i ≤ k, M ≤ ‖dyn c i‖) →
      Pullback c x k R g → c ∈ g '' disk → r^2 ≤ dist (g 0) c →
      r^2*M < A*R := by
  obtain ⟨C,b,F⟩ := RootFloor.bound
  refine ⟨2*C,by linarith only [b],?_⟩
  rintro c x k r R M g s H m l h ⟨v,t,d⟩ E
  have Q (z) (q : z ∈ disk) (u : dist (g z) c ≤ r^2) :
      ‖deriv g z‖ ≤ C*R/M := by
    obtain ⟨i,p,j⟩ := F s H u
    have y := (l i p).trans j
    rw [(state c (g z) k).2.deriv] at y
    rw [le_div_iff₀ m,mul_comm,← h.slope q,← mul_assoc]
    exact mul_le_mul_of_nonneg_right y (norm_nonneg _)
  have V := travel h.ana t d (sq_pos_of_pos H.pos) E Q
  rw [← mul_div_assoc,lt_div_iff₀ m,← mul_assoc] at V
  exact V

end RootFloor

end
end MandelbrotArea.Periods.Surgery
