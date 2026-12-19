module

public import MandelbrotArea.SurgeryVariableDiskPaceMass
public import MandelbrotArea.LocalCubicReturn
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
# Derivative control at every earlier visit from a time and radius condition alone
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

public lemma Pace.first (h : Pace c n B ξ) (s : c ∉ attracting)
    (b : 0 < B) (v : 0 ≤ ξ) (l : i < n) (k : j ≤ i)
    (y : ‖critical j c‖ ≤ 16*‖critical i c‖) :
    1 ≤ B*Real.exp (4*ξ)*Real.exp (ξ*stretch c n i)*(((j:ℝ)+1)/((i:ℝ)+1)) := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have G (i : ℕ) : Real.exp (stretch c n i) = ‖critical i c‖/‖critical n c‖ :=
    Real.exp_log (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i)) p)
  have X : stretch c n j ≤ 4+stretch c n i := by
    rw [← Real.exp_le_exp,G,Real.exp_add,G,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ p.le
    apply y.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (show (16:ℝ)=2^4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp 1]) 4)
  have E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left X v)
  rw [mul_add,mul_comm ξ 4,Real.exp_add] at E
  have Y : (i:ℝ)+1 ≤ n := by exact_mod_cast l
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [Y,h j (k.trans_lt l),
    mul_le_mul_of_nonneg_left E (show 0 ≤ B*((j:ℝ)+1) by positivity)]

public theorem Pace.cubic (h : Pace c n B ξ) (s : c ∉ attracting)
    (b : 0 < B) (v : 0 ≤ ξ) :
    Slope c n (4096*(B*Real.exp (4*ξ))^3) (3*ξ) := by
  intro i l
  have a := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have g : ‖critical i c‖ < 16*‖critical i c‖ := by linarith only [a]
  have P : ∃ j, ‖critical j c‖ < 16*‖critical i c‖ := ⟨i,g⟩
  let j := Nat.find P
  have t : j ≤ i := Nat.find_min' P g
  have q := h.first s b v l t (Nat.find_spec P).le
  have w := LocalCubic.returns (m:=j+1) (no_short_of_out s (i+1)) (Nat.succ_pos _)
    (fun i f ↦ le_of_not_gt (Nat.find_min P (show i < j by omega)))
  rw [Nat.cast_succ] at w
  have R := one_le_pow₀ q (n:=3)
  rw [mul_pow,mul_pow] at R
  have d := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
  rw [← one_div,div_le_iff₀ d,mul_assoc 3,
    show (3:ℝ)*(ξ*stretch c n i) = (3:ℕ)*(ξ*stretch c n i) by norm_num,Real.exp_nat_mul]
  linarith only [R,mul_le_mul_of_nonneg_left w
    (show 0 ≤ (B*Real.exp (4*ξ))^3*Real.exp (ξ*stretch c n i)^3 by positivity)]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
