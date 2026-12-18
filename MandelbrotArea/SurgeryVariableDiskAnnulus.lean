module

public import MandelbrotArea.SurgeryVariableDiskSlice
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
# A high inverse derivative mass in one logarithmic annulus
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

public lemma nonnegative (s : c ∉ attracting) (d : Contacts.Deep c n 1) (l : i < n) :
    0 ≤ stretch c n i := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s n))]
  exact d i l

public lemma term (s : c ∉ attracting) (n i : ℕ) (α : ℝ) :
    Real.exp (α*stretch c n i)*Weight.term c n i =
      Real.exp ((α-2)*stretch c n i)*‖dyn c (i+1)‖⁻¹ := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have e := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have a : Real.exp (stretch c n i) = ‖critical i c‖/‖critical n c‖ :=
    Real.exp_log (div_pos e p)
  rw [Weight.term,sub_mul,Real.exp_sub,two_mul,Real.exp_add,a,div_eq_mul_inv _ ‖dyn c (i+1)‖]
  field_simp

public lemma term_le (s : c ∉ attracting) (d : Contacts.Deep c n 1)
    (l : i < n) (a : α ≤ 2) :
    Real.exp (α*stretch c n i)*Weight.term c n i ≤ ‖dyn c (i+1)‖⁻¹ := by
  rw [term s]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (nonnegative s d l)))

public theorem annulus (s : c ∉ attracting) (d : Contacts.Deep c n 1) (b : 0 < B)
    (e : 0 < α) (u : α ≤ 2) (v : ∀ i ∈ I, i < n)
    (m : B/(1-Real.exp (-(α/2))) < ∑ i ∈ I, Real.exp (α/2*stretch c n i)*Weight.term c n i) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ J : Finset ℕ, J ⊆ I ∧
      (∀ i ∈ J, t ≤ stretch c n i ∧ stretch c n i < t+1) ∧
      B*Real.exp ((2-α)*t) < ∑ i ∈ J, ‖dyn c (i+1)‖⁻¹ := by
  let w := fun i ↦ Real.exp ((α-2)*stretch c n i)*‖dyn c (i+1)‖⁻¹
  have H : B/(1-Real.exp (-(α/2))) < ∑ i ∈ I, Real.exp (-(α/2)*stretch c n i)*w i := by
    apply lt_of_lt_of_eq m
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [term s]
    unfold w
    rw [← mul_assoc,← Real.exp_add]
    exact congrArg (fun x ↦ Real.exp x*‖dyn c (i+1)‖⁻¹) (by ring)
  obtain ⟨t,a,J,l,h,z⟩ := slice (half_pos e) b (stretch c n) w
    (fun i r ↦ ⟨nonnegative s d (v i r),by unfold w; positivity⟩) H
  refine ⟨t,a,J,l,h,?_⟩
  apply (mul_lt_mul_of_pos_right z (Real.exp_pos _)).trans_le
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i r
  unfold w
  rw [mul_right_comm,← Real.exp_add]
  apply mul_le_of_le_one_left (by positivity)
  rw [Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left (h i r).1 (sub_nonneg.mpr u)]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
