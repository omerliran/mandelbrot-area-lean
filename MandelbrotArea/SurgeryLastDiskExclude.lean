module

public import MandelbrotArea.SurgeryLastDiskGuard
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
# Uniform derivative lower bound by strict descent in the terminal time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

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

public theorem exclude :
    ∃ A : ℝ, 4096 ≤ A ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → ¬Failure c x n r A := by
  obtain ⟨η,e,F⟩ := shorten
  obtain ⟨K,v,H⟩ := guarded e
  let A := max 4096 (8*K)
  have b : 4096 ≤ A := le_max_left _ _
  have o : 8*K ≤ A := le_max_right _ _
  refine ⟨A,b,?_⟩
  intro c x n r s
  induction n using Nat.strong_induction_on generalizing x r with
  | h n ih =>
    intro h
    have g := H h (fun y z e t p j ↦ le_of_not_gt fun q ↦ by
      obtain ⟨k,l,x',r',V⟩ := F s h b e t p j q
      exact ih k l V)
    have u := h.pos
    have S : 8*r*‖dyn c n‖ ≤ 1 := by
      linarith only [h.input,mul_le_mul_of_nonneg_left g u.le,
        mul_le_mul_of_nonneg_right o (mul_nonneg u.le (norm_nonneg (deriv ((quad c)^[n]) x)))]
    linarith only [h.base,pow_le_pow_left₀ (by positivity) S 2]

public theorem bound :
    ∃ A : ℝ, 4096 ≤ A ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Clear c n r →
      (∃ y, (quad c)^[n] y = 0 ∧ dist y c ≤ r^2) →
      1 < 32*r^2*‖dyn c n‖^2 → dist x c ≤ r^2 →
      1 ≤ A*max r ‖(quad c)^[n] x‖*‖deriv ((quad c)^[n]) x‖ := by
  obtain ⟨A,a,G⟩ := exclude
  refine ⟨A,a,?_⟩
  intro c x n r s h q w e
  have b : 0 ≤ A := by linarith only [a]
  by_contra! t
  exact G s ⟨h,q,w,e,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) b) (norm_nonneg _)) t,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) b) (norm_nonneg _)) t⟩

end LastDisk

end
end MandelbrotArea.Periods.Surgery
