module

public import MandelbrotArea.SurgeryVariableDiskSpan
import Mathlib.Analysis.Complex.ExponentialBounds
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
# Time of entry into the larger disk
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

public lemma entry (s : c ∉ attracting) (p : 0 < r)
    (a : α ≤ 2) (e : 0 ≤ α)
    (l : ‖critical i c‖ < 4*r) (y : r = Real.exp d*‖critical n c‖) :
    Real.exp ((2-α)*stretch c n i) ≤ Real.exp 4 * Real.exp ((2-α)*d) := by
  have h := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have v : Real.exp (stretch c n i) = ‖critical i c‖/‖critical n c‖ :=
    Real.exp_log (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i)) h)
  have g : stretch c n i ≤ 2+d := by
    rw [← Real.exp_le_exp,v,Real.exp_add,div_le_iff₀ h,mul_assoc,← y]
    have b : 4 ≤ Real.exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      exact (show (4:ℝ) = 2*2 by norm_num).trans_le
        (mul_self_le_mul_self (by norm_num) (by linarith only [Real.add_one_le_exp 1]))
    exact l.le.trans (mul_le_mul_of_nonneg_right b p.le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr a),e]

public lemma earlier (s : c ∉ attracting) (b : 0 < B)
    (l : 0 < C) (v : α ≤ 2) (e : 0 ≤ α)
    (h : ∀ i ∈ I, i < n ∧ T*r < ‖critical i c‖ ∧
      Real.exp D*‖critical n c‖ ≤ ‖critical i c‖ ∧
      ‖critical i c‖ < Real.exp (D+1)*‖critical n c‖)
    (m : B*Real.exp 4*C*Real.exp ((2-α)*D) < I.card)
    (w : ∀ k ≤ n, (∀ i, i+1 < k → 4*(Real.exp D*‖critical n c‖) ≤ ‖critical i c‖) →
      (I.card:ℝ)*k ≤ C*n) :
    ∃ i < n, (∀ j < i, T*r < ‖critical j c‖ ∧ ‖critical i c‖ < ‖critical j c‖) ∧
      B*((i:ℝ)+1)*Real.exp ((2-α)*stretch c n i) < n := by
  have H : 0 < (I.card:ℝ) := lt_trans (by positivity) m
  obtain ⟨u,g⟩ := Finset.card_pos.mp (by exact_mod_cast H)
  let R := Real.exp D*‖critical n c‖
  have P : 0 < R := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (LocalSize.no_zero s n))
  have k : ‖critical u c‖ < 4*R := by
    have q := (h u g).2.2.2
    rw [Real.exp_add,mul_comm (Real.exp D),mul_assoc] at q
    exact q.trans (mul_lt_mul_of_pos_right
      (show Real.exp 1 < 4 by linarith only [Real.exp_one_lt_three]) P)
  have Y : ∃ i : ℕ, ‖critical i c‖ < 4*R := ⟨u,k⟩
  let i := Nat.find Y
  have j : i < n := (Nat.find_min' Y k).trans_lt (h u g).1
  have V : ‖critical i c‖ < 4*R := Nat.find_spec Y
  have F (j) (o : j < i) : 4*R ≤ ‖critical j c‖ := le_of_not_gt (Nat.find_min Y o)
  refine ⟨i,j,fun a x ↦ ⟨((h u g).2.1.trans k).trans_le (F a x),V.trans_le (F a x)⟩,?_⟩
  have A := w (i+1) j (fun j q ↦ F j (by omega))
  rw [Nat.cast_succ] at A
  have X := entry s P v e V rfl
  apply lt_of_mul_lt_mul_left _ l.le
  apply lt_of_lt_of_le _ A
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left X
    (show 0 ≤ B*((i:ℝ)+1) by positivity)) l.le)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right m (show 0 < (i:ℝ)+1 by positivity))
  ring

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
