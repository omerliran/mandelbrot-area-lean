module

public import MandelbrotArea.TraceLoosePacking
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# An exponential lower bound with arbitrarily small exponent away from zero
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public theorem count (p : 1 < L) (d : 0 < δ) :
    ∃ K : ℕ, ∀ {c z : ℂ} {n : ℕ}, Free c z → Clear c z n δ → Confined c z n →
      (records (weighted L c z) n 0).card ≤ K := by
  have u := zero_lt_one.trans p
  obtain ⟨A,R,H⟩ := slack (inv_pos.mpr u) (inv_lt_one_of_one_lt₀ p) d
  have a : 0 < R-R*(1+A)*L⁻¹ := by
    rw [mul_assoc]
    exact sub_pos.mpr (mul_lt_of_lt_one_right H.radius H.contraction)
  obtain ⟨K,W⟩ := packing a
  refine ⟨K,?_⟩
  intro c z n s b e
  apply W _ (fun i ↦ (quad c)^[i] z)
  · intro i h
    exact e _ (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2.le
  intro i y j w l
  obtain ⟨m,t⟩ := Finset.mem_filter.mp y
  have Y := (Finset.mem_Ico.mp m).2
  have J := (Finset.mem_Ico.mp (Finset.mem_filter.mp w).1).2
  have v : Clear c ((quad c)^[i] z) (j-i) δ := by
    intro k u
    rw [← iterate_add_apply]
    exact b _ (by omega)
  have T := H.separated (s.shift i) v (by omega)
    (fun k r ↦ late b d p Y.le t (by omega))
  rw [← iterate_add_apply,Nat.sub_add_cancel l.le] at T
  exact T

public lemma payment (p : 1 < L) (b : Clear c z n δ) (d : 0 < δ)
    (u : i < n) : weighted L c z i ≤ (1+δ⁻¹)*weighted L c z (i+1) := by
  have A : 1 ≤ (1+δ⁻¹)*(L * (2*‖(quad c)^[i] z‖)) := by
    have r : δ ≤ L * (2*‖(quad c)^[i] z‖) :=
      (b i u).trans ((by linarith only [b i u,d] :
        ‖(quad c)^[i] z‖ ≤ 2*‖(quad c)^[i] z‖).trans
          (le_mul_of_one_le_left (by positivity) p.le))
    exact (inv_mul_cancel₀ d.ne').symm.le.trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) r d.le (by positivity))
  unfold weighted
  rw [step,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right A
    (mul_nonneg (pow_nonneg (zero_le_one.trans p.le) i) (norm_nonneg (mulAt c z i)))]

public theorem away (p : 1 < L) (d : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c z : ℂ} {n : ℕ}, Free c z → Clear c z n δ → Confined c z n →
      1 ≤ C * (L^n * ‖mulAt c z n‖) := by
  obtain ⟨K,F⟩ := count p d
  have v : 1 ≤ 1+δ⁻¹ := le_add_of_nonneg_right (by positivity)
  refine ⟨_,one_le_pow₀ (n:=K) v,?_⟩
  intro c z n s b e
  have Y : 0 ≤ weighted L c z n := by
    have := zero_lt_one.trans p
    unfold weighted
    positivity
  have T := compensate v Y (fun _ ↦ payment p b d) (Nat.zero_le _)
  rw [show weighted L c z 0 = 1 by simp [weighted,mulAt,orbit]] at T
  exact T.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v (F s b e)) Y)
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
