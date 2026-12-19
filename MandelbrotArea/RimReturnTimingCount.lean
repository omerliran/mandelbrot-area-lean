module

public import MandelbrotArea.SurgeryVariableDiskGate
public import MandelbrotArea.QuadHighEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Counting visits with arbitrary polynomial timing
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Timing
open Surgery.VariableDisk QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {N J : ℕ} {ξ ω δ γ σ θ μ ρ : ℝ}

public lemma radial (s : c ∉ attracting) (n i : ℕ) :
    Real.exp (Prefix.stretch c n i) = ‖critical i c‖/‖critical n c‖ :=
  Real.exp_log (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i))
    (norm_pos_iff.mpr (LocalSize.no_zero s n)))

public theorem count (b : 0 < B) (v : 0 ≤ ξ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ} {d D : ℝ} {I : Finset ℕ},
      c ∉ attracting → Pace c n B ξ → 0 < D →
      (∀ i ∈ I, i < n ∧ d ≤ Prefix.stretch c n i ∧ Prefix.stretch c n i < d+1 ∧
        D ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ ≤ 16*D) →
      (I.card:ℝ) ≤ K*Real.exp (ξ*d) := by
  obtain ⟨C,p,F⟩ := Surgery.VariableDisk.blocks
  refine ⟨C*B*Real.exp (ξ*2),by positivity,?_⟩
  intro c n d D I s h o U
  rcases I.eq_empty_or_nonempty with rfl|a
  · simp only [Finset.card_empty,Nat.cast_zero];positivity
  let r := Real.exp d*‖critical n c‖
  have y := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have r₀ : 0 < r := by unfold r;positivity
  have Y (i) (j : i ∈ I) : r ≤ ‖critical i c‖ ∧ ‖critical i c‖ ≤ 3*r := by
    obtain ⟨_,l,m,_⟩ := U i j
    have L := Real.exp_le_exp.mpr l
    have M := Real.exp_le_exp.mpr m.le
    rw [radial s,le_div_iff₀ y] at L
    rw [radial s,div_le_iff₀ y,Real.exp_add,mul_comm (Real.exp d),mul_assoc] at M
    exact ⟨L,M.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le r₀.le)⟩
  obtain ⟨i,t⟩ := a
  have g : ‖critical i c‖ < 4*r := by linarith only [(Y i t).2,r₀]
  have H : ∃ j, ‖critical j c‖ < 4*r := ⟨i,g⟩
  let m := Nat.find H
  have l : m < n := (Nat.find_min' H g).trans_lt (U i t).1
  have W := F (I:=I) (m:=m+1) r₀ o l
    (fun j e ↦ le_of_not_gt (Nat.find_min H (show j < m by omega)))
    (fun j e ↦ ⟨(U j e).1,(Y j e).1,(Y j e).2,(U j e).2.2.2⟩)
  have Z : Prefix.stretch c n m ≤ d+2 := by
    rw [← Real.exp_le_exp,radial s,div_le_iff₀ y,Real.exp_add,mul_comm (Real.exp d),mul_assoc]
    apply (Nat.find_spec H).le.trans
    apply mul_le_mul_of_nonneg_right _ r₀.le
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [Real.add_one_le_exp 1]
  have X := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Z v)
  rw [mul_add,Real.exp_add] at X
  have R := (h m l).trans (mul_le_mul_of_nonneg_left X
    (show 0 ≤ B*((m:ℝ)+1) by positivity))
  rw [Nat.cast_succ] at W
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
  linarith only [W,mul_le_mul_of_nonneg_left R p.le]

end Timing

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
