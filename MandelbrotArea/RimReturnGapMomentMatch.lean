module

public import MandelbrotArea.RimReturnGapMomentUpper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Direction and location of a contact from the suffix moments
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Fits (c : ℂ) (n m : ℕ) (R δ : ℝ) : Prop :=
  (1-δ-2*δ^2)*R ≤ dist (critical m c) (critical n c) ∧
  (∀ q, n-m ≤ q → q ≤ n → (1-δ)*R*‖tail c q n‖ < ‖dyn c n‖) ∧
  ∃ q, n-m ≤ q ∧ q ≤ n ∧
    (1-δ) * ‖dyn c n + (critical m c - critical n c)*tail c q n‖ ≤
      (δ+4*δ^2)*‖dyn c n‖

public theorem fits (s : c ∉ attracting) (h : Hit c n m R g v) (e : 0 < δ) (t : δ ≤ 1)
    (l : i+1 = n-m) (b : 16*squares c i n ≤ (δ^2 * ‖dyn c n‖ / R)^2) :
    Fits c n m R δ := by
  let ε := δ^2*‖dyn c n‖/R
  have J := norm_pos_iff.mpr (Signed.regular s n)
  have p : 0 < ε := div_pos (mul_pos (pow_pos e _) J) h.chart.pos
  have U (q : ℕ) (v : n-m ≤ q) (w : q ≤ n) : (1-δ)*R*‖tail c q n‖ < ‖dyn c n‖ :=
    upper s h e v w (by linarith only [b,less c n (show i ≤ q by omega)])
  obtain ⟨q,lq,r,σ,tσ,H⟩ := contact s p h l b
  rw [l] at lq
  let x := (critical m c - critical n c)*tail c q n
  have A : ‖dyn c n + (σ:ℂ)*x‖ ≤ 2*δ^2*‖dyn c n‖ := by
    have E : 2*ε*R = 2*δ^2*‖dyn c n‖ := by
      unfold ε
      rw [mul_assoc,div_mul_cancel₀ _ h.chart.pos.ne',← mul_assoc]
    apply H.trans
    rw [← E]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) tσ.2) h.interior.le
      dist_nonneg (by positivity)
  have G := (U q lq r).le
  have W : ‖x‖ = dist (critical m c) (critical n c) * ‖tail c q n‖ := by
    unfold x; rw [norm_mul,dist_eq_norm]
  have Y : (1-δ)*‖x‖ ≤ ‖dyn c n‖ := by
    rw [W,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.interior.le (sub_nonneg.mpr t)) (norm_nonneg _)).trans G
  refine ⟨?_,U,q,lq,r,sharp _ _ e t tσ Y A⟩
  have P := norm_le_norm_sub_add (dyn c n) (-(σ:ℂ) * x)
  rw [neg_mul,sub_neg_eq_add,norm_neg,norm_mul (σ:ℂ),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos tσ.1] at P
  have O : (1-2*δ^2)*‖dyn c n‖ ≤ dist (critical m c) (critical n c) * ‖tail c q n‖ := by
    rw [← W]
    linarith only [P,A,mul_le_of_le_one_left (norm_nonneg x) tσ.2]
  apply le_of_mul_le_mul_right _ J
  linarith only [mul_le_mul_of_nonneg_left O (mul_nonneg (sub_nonneg.mpr t) h.chart.pos.le),
    mul_le_mul_of_nonneg_right G (dist_nonneg (x:=critical m c) (y:=critical n c)),
    mul_nonneg (mul_nonneg (pow_nonneg e.le 3) h.chart.pos.le) J.le]

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
