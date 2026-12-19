module

public import MandelbrotArea.SurgeryTerminalPackingRetained
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.ExponentialBounds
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
# Inverse derivative mass at every scale before a shielded return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TerminalPacking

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

public theorem shielded_mass (b : 1 ≤ B) (p : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {k : ℕ} {A T : ℝ} {I : Finset ℕ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ → 1 ≤ T → 1 ≤ A →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖dyn c (i+1)‖⁻¹ ≤ A) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ C*A^3*T^4 := by
  obtain ⟨D,d,F⟩ := retained b p
  have o : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨D/(1-Real.exp (-1)),by positivity,?_⟩
  intro c k A T I s h y t a u
  have l : 0 < A⁻¹ := by positivity
  have V (i) (m : i ∈ I) : A⁻¹ ≤ ‖dyn c (i+1)‖ :=
    (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (s.nonzero (i+1)))).mpr (u i m).2.2
  by_contra! e
  rw [show D/(1-Real.exp (-1))*A^3*T^4 =
    D*A^2*T^4/(A⁻¹*(1-Real.exp (-1))) by field_simp] at e
  obtain ⟨x,_,J,g,H,P⟩ := VariableDisk.band l (by positivity) one_pos le_rfl V e
  rw [sub_self,zero_mul,Real.exp_zero,mul_one] at P
  apply P.not_ge
  apply F s h y t a (fun i m ↦ u i (g m))
  intro i m j r
  have z := (H j r).2
  rw [Real.exp_add,← mul_assoc] at z
  apply z.le.trans
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul (H i m).1 (by linarith only [Real.exp_one_lt_three])
    (Real.exp_pos _).le (norm_nonneg _)

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
