module

public import MandelbrotArea.SurgeryVariableDiskDescent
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
# Quantitative assumptions on earlier return times and derivatives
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

/-- Every earlier value has time times its ξ-th radius power at least a fixed
fraction of the corresponding terminal quantity. -/
@[expose] public def Pace (c : ℂ) (n : ℕ) (B ξ : ℝ) : Prop :=
  ∀ i < n, (n:ℝ) ≤ B*((i:ℝ)+1)*Real.exp (ξ*stretch c n i)

/-- A power envelope for inverse derivatives at the earlier visits. -/
@[expose] public def Slope (c : ℂ) (n : ℕ) (A ω : ℝ) : Prop :=
  ∀ i < n, ‖dyn c (i+1)‖⁻¹ ≤ A*Real.exp (ω*stretch c n i)

public lemma paced_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {n : ℕ} {B ξ d D : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < B → 0 ≤ ξ → ξ ≤ 2 → Pace c n B ξ →
      0 < D → (∀ i ∈ I, i < n ∧ d ≤ stretch c n i ∧ stretch c n i < d+1 ∧
        D ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ ≤ 16*D) →
      (I.card:ℝ) ≤ B*Real.exp 4*C*Real.exp (ξ*d) := by
  obtain ⟨C,p,F⟩ := blocks
  refine ⟨C,p,?_⟩
  intro c n B ξ d D I s b v e h o w
  by_contra! H
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have z (i) (t : i ∈ I) : Real.exp d*‖critical n c‖ ≤ ‖critical i c‖ ∧
      ‖critical i c‖ < Real.exp (d+1)*‖critical n c‖ := by
    have y : Real.exp (stretch c n i) = ‖critical i c‖/‖critical n c‖ :=
      Real.exp_log (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i)) r)
    rw [← le_div_iff₀ r,← div_lt_iff₀ r,← y,Real.exp_le_exp,Real.exp_lt_exp]
    exact ⟨(w i t).2.1,(w i t).2.2.1⟩
  have k : 2-(2-ξ) = ξ := by ring
  rw [← k] at H
  obtain ⟨i,l,_,j⟩ := earlier (r:=0) (T:=0) s b p (by linarith only [v] : 2-ξ ≤ 2)
    (sub_nonneg.mpr e) (I:=I) (fun i t ↦ ⟨(w i t).1,
      by rw [mul_zero]; exact norm_pos_iff.mpr (LocalSize.no_zero s i),z i t⟩) H (by
      intro j l g
      apply F (by positivity) o l g
      intro i t
      refine ⟨(w i t).1,(z i t).1,?_,(w i t).2.2.2⟩
      have u := (z i t).2
      rw [Real.exp_add,mul_comm (Real.exp d),mul_assoc] at u
      exact u.le.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)))
  rw [k] at j
  exact j.not_ge (h i l)

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
