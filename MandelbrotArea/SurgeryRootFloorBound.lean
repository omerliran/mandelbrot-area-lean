module

public import MandelbrotArea.SurgeryRootFloorWalk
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
# Derivative on a central disk relative to the running critical minimum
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

public theorem bound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ}, c ∉ attracting →
      LastDisk.Clear c n r → dist x c ≤ r^2 →
      ∃ i ≤ n, ‖dyn c i‖ ≤ A*‖deriv ((quad c)^[n]) x‖ := by
  obtain ⟨B,b,F⟩ := step
  obtain ⟨A,a,G⟩ := transfer b
  refine ⟨A,a,?_⟩
  intro c x n r s h t
  induction n using Nat.strong_induction_on generalizing r x with
  | h n ih =>
    by_cases Q : ∀ z, dist z c ≤ r^2 →
        InjOn ((quad c)^[n]) (ball z (r^2/(16*B)))
    · exact ⟨n,le_rfl,G h.pos t Q⟩
    push Not at Q
    obtain ⟨z,m,l⟩ := Q
    obtain ⟨k,d,y,u,U,T,J⟩ := F s h t m l
    obtain ⟨i,v,P⟩ := ih k d U T
    exact ⟨i,v.trans d.le,P.trans (mul_le_mul_of_nonneg_left J (zero_le_one.trans a))⟩

end RootFloor

end
end MandelbrotArea.Periods.Surgery
