module

public import MandelbrotArea.RimReturnGapFoldMixed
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
# A necessary mixed lower bound on the contributions of reflected times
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
namespace FoldScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma scaled (a : 1 ≤ A) (k : 1 ≤ K) (t : 0 < T) (y : 0 ≤ D)
    (h : 1 < K*B) (r : C ≤ A/T)
    (z : level A B ^ n ≤ level A (C+D)) :
    1 < (K*(1+A))^n * (1/T+D) := by
  have x := one_pos.trans_le a
  have p := one_pos.trans_le k
  have w : 1 ≤ K*(1+A)*level A B := by
    unfold level
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity : 1+A ≠ 0)]
    rcases le_total 1 B with e|e
    · rw [min_eq_left e,mul_one];exact k
    rw [min_eq_right e];exact h.le
  have v : level A (C+D) < 1/T+D := by
    unfold level
    rw [div_lt_iff₀ (by positivity : 0 < 1+A)]
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [show (1/T+D)*(1+A) = 1/T + A/T + D + D*A by ring]
    linarith only [r,one_div_pos.mpr t,mul_nonneg y x.le]
  have q := one_le_pow₀ w (n:=n)
  rw [mul_pow] at q
  exact lt_of_le_of_lt q (mul_lt_mul_of_pos_left (z.trans_lt v) (by positivity))

public theorem cost (p : 0 < δ) (b : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ {T : ℝ}, 0 < T →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ I : Finset ℕ, Active c n (‖critical n c‖+T*‖critical n c‖) I ∧
            ∀ J : Finset ℕ,
              1 < L ^ (2^(I ∩ J).card : ℕ) *
                (1/T + ∑ i ∈ I \ J, ‖critical n c‖^2*rate c i/2) := by
  obtain ⟨K,k,H⟩ := forced p b
  obtain ⟨A,a,F⟩ := uniform b
  refine ⟨K*(1+A),one_le_mul_of_one_le_of_one_le k (by linarith only [a]),?_⟩
  intro c s f T t
  filter_upwards [H s f t] with n W
  intro m h l d
  have u := norm_pos_iff.mpr (LocalSize.no_zero s n)
  obtain ⟨Y,Z⟩ := F s h
  obtain ⟨g,D,I,E,R⟩ := mixed s (mul_pos t u) (sq_pos_of_pos u) a Y
  refine ⟨I,E,?_⟩
  intro J
  have Q := R J 0 le_rfl
  rw [add_zero,add_zero,initial s t] at Q
  apply scaled a k t _ (W h l d D) (div_le_div_of_nonneg_right Z t.le) Q
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg
    (mul_nonneg (sq_nonneg _) (rate_nonneg c i)) (by norm_num)

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
