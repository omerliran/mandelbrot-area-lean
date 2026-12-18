module

public import MandelbrotArea.SurgeryVariableDiskFar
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
# Concentrating the far visits in one derivative interval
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

public theorem band (p : 0 < μ) (b : 0 < B) (e : 0 < η) (u : η ≤ 1)
    (v : ∀ i ∈ I, μ ≤ ‖dyn c (i+1)‖)
    (h : B/(μ*(1-Real.exp (-η))) < ∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ J : Finset ℕ, J ⊆ I ∧
      (∀ i ∈ J, μ*Real.exp t ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ < μ*Real.exp (t+1)) ∧
      B*Real.exp ((1-η)*t) < J.card := by
  let X := fun i ↦ Real.log (‖dyn c (i+1)‖/μ)
  let w := fun i ↦ Real.exp ((η-1)*X i)
  have P (i) (a : i ∈ I) : 0 ≤ X i :=
    Real.log_nonneg ((le_div_iff₀ p).mpr (by rw [one_mul]; exact v i a))
  have Q (i) (a : i ∈ I) : Real.exp (X i) = ‖dyn c (i+1)‖/μ :=
    Real.exp_log (div_pos (p.trans_le (v i a)) p)
  have H : B/(1-Real.exp (-η)) < ∑ i ∈ I, Real.exp (-η*X i)*w i := by
    rw [show B/(1-Real.exp (-η)) = μ*(B/(μ*(1-Real.exp (-η)))) by
      have q : 0 < 1-Real.exp (-η) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos e))
      field_simp]
    apply (mul_lt_mul_of_pos_left h p).trans_eq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i a
    unfold w
    rw [← Real.exp_add,show -η*X i + (η-1)*X i = -X i by ring,Real.exp_neg,Q i a,
      inv_div,div_eq_mul_inv]
  obtain ⟨t,x,J,l,m,z⟩ := slice e b X w (fun i r ↦ ⟨P i r,(Real.exp_pos _).le⟩) H
  refine ⟨t,x,J,l,?_,?_⟩
  · intro i r
    obtain ⟨j,k⟩ := m i r
    have y : μ*Real.exp (X i) = ‖dyn c (i+1)‖ := by
      rw [Q i (l r),mul_div_cancel₀ _ p.ne']
    rw [← y]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr j) p.le,
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr k) p⟩
  apply (mul_lt_mul_of_pos_right z (Real.exp_pos _)).trans_le
  rw [Finset.sum_mul,show (J.card:ℝ) = ∑ _i ∈ J, (1:ℝ) by simp]
  apply Finset.sum_le_sum
  intro i r
  unfold w
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left (m i r).1 (sub_nonneg.mpr u)]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
