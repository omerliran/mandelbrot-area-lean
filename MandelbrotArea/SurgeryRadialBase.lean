module

public import MandelbrotArea.SurgeryCopiesCoverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas



/-!
# Smooth radial stretches with adjustable compression
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

@[expose] public def stretch (m : ℕ) (z : ℂ) := z^(m+1) * (conj z)^m

public lemma stretch_norm (m : ℕ) (z : ℂ) : ‖stretch m z‖ = ‖z‖^(2*m+1) := by
  rw [stretch,norm_mul,norm_pow,norm_pow,Complex.norm_conj,← pow_add,
    show m+1+m=2*m+1 by omega]

public lemma stretch_real (m : ℕ) (z : ℂ) :
    stretch m z = (((‖z‖:ℝ):ℂ)^(2*m))*z := by
  rw [stretch,pow_succ',mul_assoc,← mul_pow,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_mul,mul_comm]

public lemma stretch_injective (m : ℕ) : Injective (stretch m) := by
  intro x y e
  have a := congrArg norm e
  rw [stretch_norm,stretch_norm,pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    (Nat.succ_ne_zero (2*m))] at a
  by_cases p : ‖y‖ = 0
  · exact (norm_eq_zero.mp (a.trans p)).trans (norm_eq_zero.mp p).symm
  rw [stretch_real,stretch_real,a] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p)) e

public lemma stretch_surjective (m : ℕ) : Surjective (stretch m) := by
  intro x
  by_cases a : x = 0
  · exact ⟨0,by simp [stretch,a]⟩
  let t := ‖x‖ ^ (((2*m+1:ℕ):ℝ)⁻¹)
  have p : 0 < t := Real.rpow_pos_of_pos (norm_pos_iff.mpr a) _
  have e : ‖x‖ = t^(2*m+1) :=
    (Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero _)).symm
  have b : (t:ℂ)^(2*m) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne')
  refine ⟨x/(t:ℂ)^(2*m),?_⟩
  have u : ‖x/(t:ℂ)^(2*m)‖ = t := by
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le,e,pow_succ',
      mul_div_cancel_right₀ _ (pow_ne_zero _ p.ne')]
  rw [stretch_real,u,mul_div_cancel₀ _ b]
end Copies
end
end MandelbrotArea.Periods.Surgery
