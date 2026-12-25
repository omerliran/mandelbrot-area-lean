module

public import MandelbrotArea.SparsePoleLower
import Mathlib.Tactic.TFAE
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One empty interpolation annulus among finitely many scales
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparsePole
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward Pushforward.Rings Renorm.Recurrence
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}

public lemma smaller (p : 0 < k) (a : 0 < r) (e : 6*(k:ℝ)^3*r = R)
    (w : ¬ Clear c n k r) :
    (close c n (r/(2*(k:ℝ)))).card < (close c n R).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (close_mono (relative p a e.le))).mpr
  unfold Clear at w
  push Not at w
  obtain ⟨j,l,s,t⟩ := w
  refine ⟨j,mem_close.mpr ⟨l,t.le.trans e.le⟩,fun h ↦ ?_⟩
  exact s.not_ge ((le_div_iff₀' (by positivity)).mp (mem_close.mp h).2)

public theorem annulus (p : 0 < k) (a : 0 < R) (d : (close c n R).card < b) :
    ∃ r, 0 < r ∧ 6*(k:ℝ)^3*r ≤ R ∧ R ≤ (12*(k:ℝ)^4)^b*r ∧ Clear c n k r := by
  induction b generalizing R with
  | zero => omega
  | succ b ih =>
    let r := R / (6*(k:ℝ)^3)
    have v : 0 < r := by unfold r;positivity
    have e : 6*(k:ℝ)^3*r = R := mul_div_cancel₀ _ (by positivity)
    have w := relative p v e.le
    have h : R = (12*(k:ℝ)^4)*(r/(2*(k:ℝ))) := by
      rw [← e]
      field_simp
      ring
    by_cases q : Clear c n k r
    · refine ⟨r,v,e.le,?_,q⟩
      have y : (1:ℝ) ≤ k := by exact_mod_cast p
      have z : 6*(k:ℝ)^3 ≤ 12*(k:ℝ)^4 := by
        exact mul_le_mul (by norm_num) (pow_le_pow_right₀ y (by decide))
          (by positivity) (by norm_num)
      rw [← e]
      exact mul_le_mul_of_nonneg_right
        (z.trans (show 12*(k:ℝ)^4 ≤ (12*(k:ℝ)^4)^(b+1) from by
          simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 12*(k:ℝ)^4 from
            one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ y)) (Nat.succ_pos b))) v.le
    obtain ⟨t,g,H,G,f⟩ := ih (R:=r/(2*(k:ℝ))) (by positivity) (by
      have := smaller p v e q
      omega)
    refine ⟨t,g,H.trans w,?_,f⟩
    rw [h,pow_succ' _ b,mul_assoc (12*(k:ℝ)^4) _ t]
    exact mul_le_mul_of_nonneg_left G (by positivity)
end SparsePole
end
end MandelbrotArea.Periods
