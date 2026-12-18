module

public import MandelbrotArea.SurgeryLayerObstruction
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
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
# Logarithmic energy of any finite weighted configuration in the unit disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}

variable {ι : Type*} {F : Finset ι} {X : ι → ℂ} {W : ι → ℝ}

@[expose] public def kernel (α : ℝ) (x y : ℂ) :=
  -Real.log ‖1 - (α:ℂ)*x*conj y‖

@[expose] public def moment (F : Finset ι) (W : ι → ℝ) (X : ι → ℂ) (m : ℕ) :=
  ∑ i ∈ F, (W i : ℂ) * X i ^ m

@[expose] public def totalKernel (F : Finset ι) (W : ι → ℝ) (X : ι → ℂ) (α : ℝ) :=
  ∑ i ∈ F, ∑ j ∈ F, W i * W j * kernel α (X i) (X j)

public lemma inside (p : 0 ≤ α) (q : α < 1) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ‖(α:ℂ)*x*conj y‖ < 1 := by
  rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  exact ((mul_le_of_le_one_right (by positivity) v).trans (mul_le_of_le_one_right p u)).trans_lt q

public lemma expansion (p : 0 ≤ α) (q : α < 1) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ (((α:ℂ)*x*conj y)^m / m).re) (kernel α x y) := by
  simpa only [Complex.neg_re,Complex.log_re,kernel] using
    Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log (inside p q u v))

public lemma factor (F : Finset ι) (W : ι → ℝ) (X : ι → ℂ) (m : ℕ) (α : ℝ) :
    (∑ i ∈ F, ∑ j ∈ F, W i * W j * (((α:ℂ)*X i*conj (X j))^m / m).re) =
      α^m / m * ‖moment F W X m‖^2 := by
  let z := moment F W X m
  have k : α^m / m * ‖moment F W X m‖^2 =
      ((((α:ℂ)^m / m) * z) * conj z).re := by
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_div,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  rw [k]
  unfold z moment
  rw [Finset.mul_sum,Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,Complex.conj_ofReal]
  rw [show (α:ℂ)^m / m * ((W i:ℂ)*X i^m) * ((W j:ℂ)*conj (X j)^m) =
    ((W i * W j:ℝ):ℂ) * (((α:ℂ)*X i*conj (X j))^m / m) by
      rw [Complex.ofReal_mul,mul_pow,mul_pow]; ring]
  simp [Complex.mul_re]

end Energy

end
end MandelbrotArea.Periods.Surgery
