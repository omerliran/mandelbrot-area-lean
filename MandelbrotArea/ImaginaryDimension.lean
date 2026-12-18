module

public import MandelbrotArea.MixedSequences
public import MandelbrotArea.DigitDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Positive dimension of a covered nonreal family

There are 32 choices per level, comprising two imaginary directions and
sixteen possible lengths. Their uniform contraction and separation bounds
give Hausdorff dimension at least 1/57.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

open scoped ENNReal

@[expose] public def digit (i : Fin 32) : Symbol :=
  ⟨some (decide (16 ≤ i.val)),i.val%16⟩

public lemma digit_injective : Injective digit := by
  intro i j e
  have h := congrArg Symbol.direction e
  have k := congrArg Symbol.wait e
  simp [digit] at h k
  exact Fin.ext (by omega)

public lemma digit_length (i : Fin 32) : (digit i).count ≤ 94 := by
  simp [digit,Symbol.count]
  omega

@[expose] public def encode (v : ℕ → Fin 32) : Word := digit ∘ v

@[expose] public def imagePoint (v : ℕ → Fin 32) := parameter (encode v)

public lemma scale_lower (v : ℕ → Fin 32) (n : ℕ) :
    ((32:ℝ)^n)⁻¹ ^ 57 ≤ ‖(stage (encode v) n).val.t‖ := by
  induction n with
  | zero => simp [stage,Window.unit]
  | succ n ih =>
    have l := digit_length (v n)
    have u : 3*8^(digit (v n)).count ≤ (32:ℝ)^57 := by
      have b := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) l
      linarith
    have p : (encode v n).direction ≠ none := by simp [encode,digit]
    rw [stage,pow_succ _ n,mul_inv,mul_pow]
    apply le_trans _ ((encode v n).scale _ p)
    apply mul_le_mul ih _ (by positivity) (norm_nonneg _)
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by positivity) u

public theorem image_dimension :
    (1:ℝ≥0∞)/57 ≤ dimH (range imagePoint) := by
  have t := digit_dimension (by decide : 1 < 32) (by decide : 0 < 57) imagePoint
    (by positivity : (0:ℝ) < 8^(94+2)) (by
      intro v w n p q
      have h : ∀ i < n, encode v i = encode w i := fun i u ↦ congrArg digit (p i u)
      have e : encode v n ≠ encode w n := fun a ↦ q (digit_injective a)
      have l := separation h e (digit_length (v n)) (digit_length (w n))
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at l
      push_cast
      exact (scale_lower v n).trans l)
  simpa using t

/-- The set for which all the component claims are proved, including the
numerical constant and unbounded primitive renormalization. -/
@[expose] public def family := {c : ℂ | 49/50 ≤ |c.im| ∧ c ∈ exceptional ∧
  PrimitiveInfinite c ∧ Ample c ∧ ∃ q m, Bands c q m ∧
    ∃ U : ℕ → ↑components, Injective U ∧
      ∀ j, period (U j) = q j ∧ dist c (central (U j)).val ^ 2 * π ≤ 40*volume.real (U j).val}

public theorem subset : range imagePoint ⊆ family := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨a,b,c⟩ := coverage (encode v)
  exact ⟨nonreal (by simp [encode,digit] : (encode v 0).direction ≠ none),
    a,b,c,_,_,bands (encode v),uniform (encode v)⟩

public theorem dimension : 1/57 ≤ dimH family :=
  image_dimension.trans (dimH_mono subset)

public theorem null : volume family = 0 := by
  refine measure_mono_null ?_ bands_null
  rintro c ⟨_,_,_,_,q,m,h,_⟩
  exact ⟨q,m,h⟩

end Imaginary

end
end MandelbrotArea.Periods.Renorm
