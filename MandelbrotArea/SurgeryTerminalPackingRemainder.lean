module

public import MandelbrotArea.SurgeryTerminalPackingTail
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
# Removing the weak visits leaves a uniformly summable tail at all shielded returns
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

public theorem shielded_tail (b : 1 ≤ B) (p : 0 < δ) (a : 1 ≤ A) (w : 0 ≤ ω)
    (y : 4+3*ω < (m:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ} {t : ℝ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ → 0 ≤ t →
      (∀ i ∈ I, i ≤ k ∧ t ≤ stretch c k i ∧
        ‖dyn c (i+1)‖⁻¹ ≤ A*Real.exp (ω*stretch c k i)) →
      (∑ i ∈ I, High.atom c k i m) ≤ C*Real.exp (-((m:ℝ)-(4+3*ω))*t) := by
  obtain ⟨D,d,F⟩ := radial_mass b p a w
  have g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr y)))
  refine ⟨D*Real.exp (4+3*ω)/_,div_pos (by positivity) g,?_⟩
  intro c k I t s h e v u
  have H (x : ℝ) (q : t ≤ x) (J : Finset ℕ) (r : J ⊆ I)
      (f : ∀ i ∈ J, stretch c k i ≤ x) :
      (∑ i ∈ J, ‖dyn c (i+1)‖⁻¹) ≤ D*Real.exp ((4+3*ω)*x) := by
    apply F s h e (v.trans q)
    intro i l
    obtain ⟨j,_,o⟩ := u _ (r l)
    exact ⟨j,f i l,o.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (f i l) w)) (by positivity))⟩
  rw [div_mul_eq_mul_div]
  apply le_trans _ (tail (Prefix.stretch c k) (fun i ↦ ‖dyn c (i+1)‖⁻¹)
    d (by positivity) y (fun i l ↦ ⟨(u i l).2.1,by positivity⟩) H)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [High.atom,neg_mul,Real.exp_neg,Real.exp_nat_mul,Timing.radial s.exceptional_mem.2,
    ← inv_pow,inv_div,div_eq_mul_inv]

public theorem shielded_energy (b : 1 ≤ B) (p : 0 < δ) (a : 1 ≤ A) (w : 0 ≤ ω)
    (y : 4+3*ω < (m:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {k : ℕ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ →
      Slope c k A ω → High.energy c k m ≤ C := by
  obtain ⟨D,d,F⟩ := shielded_tail b p a w y
  obtain ⟨E,e,G⟩ := shielded_mass b p
  obtain ⟨α,x,_,U⟩ := Extension.base b
  refine ⟨D+(1/α)^m*(E*A^3),by positivity,?_⟩
  intro c k s h t H
  let f := fun i ↦ 0 ≤ stretch c k i
  unfold High.energy
  rw [← Finset.sum_filter_add_sum_filter_not _ f]
  apply add_le_add
  · simpa only [mul_zero,Real.exp_zero,mul_one] using F s h t le_rfl
      (I:=(Finset.range k).filter f) (fun i l ↦
        have j := Finset.mem_range.mp (Finset.mem_filter.mp l).1
        ⟨j.le,(Finset.mem_filter.mp l).2,H i j⟩)
  let I := (Finset.range k).filter fun i ↦ ¬f i
  have V (i) (l : i ∈ I) :
      i ≤ k ∧ ‖critical i c‖ ≤ 1*‖critical k c‖ ∧ ‖dyn c (i+1)‖⁻¹ ≤ A := by
    have j := Finset.mem_range.mp (Finset.mem_filter.mp l).1
    have q : stretch c k i ≤ 0 := (lt_of_not_ge (Finset.mem_filter.mp l).2).le
    refine ⟨j.le,?_,(H i j).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos w q)))⟩
    rw [← div_le_iff₀ (norm_pos_iff.mpr (s.no_center k)),← Timing.radial s.exceptional_mem.2]
    exact Real.exp_le_one_iff.mpr q
  have Y := G s h t (le_refl 1) a V
  rw [one_pow,mul_one] at Y
  apply le_trans _ (mul_le_mul_of_nonneg_left Y (by positivity : 0 ≤ (1/α)^m))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i l
  rw [High.atom,div_eq_mul_inv _ ‖dyn c (i+1)‖]
  have R := (U s.exceptional_mem.2 h).earlier i (V i l).1
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (s.no_center i)) x]
  linarith only [R]

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
