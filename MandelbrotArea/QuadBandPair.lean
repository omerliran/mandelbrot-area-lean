module

public import MandelbrotArea.QuadBandSignal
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

/-!
# Two dilations eliminate the first Taylor coefficient
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

/-- The coefficient of the simple pole and the constant analytic
coefficient will both be normalized to one. -/
@[expose] public def normal (a : ℂ) (H : ℂ → ℂ) (z : ℂ) := 2*a/z^2 + 1/z + H z

@[expose] public def dilate (F : ℂ → ℂ) (t : ℂ) (z : ℂ) := F (t*z)

@[expose] public def difference (H : ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  skew (dilate H t) z - skew (dilate H (2*t)) z / 2

public lemma skew_analytic (h : AnalyticOnNhd ℂ H (closedBall 0 (8*t)))
    (p : 0 < t) (u : ‖v‖ ≤ 2*t) : AnalyticOnNhd ℂ (skew (dilate H v)) (closedBall 0 4) := by
  have e (z : ℂ) (m : z ∈ closedBall (0:ℂ) 4) : v*z ∈ closedBall (0:ℂ) (8*t) := by
    rw [mem_closedBall_zero_iff,norm_mul]
    exact (mul_le_mul u (mem_closedBall_zero_iff.mp m) (norm_nonneg _) (by positivity)).trans
      (by linarith)
  intro z m
  have a : AnalyticAt ℂ (dilate H v) z := (h _ (e z m)).comp (analyticAt_const.mul analyticAt_id)
  have b : AnalyticAt ℂ (dilate H v) (-z) :=
    (h _ (e (-z) (by simpa using m))).comp (analyticAt_const.mul analyticAt_id)
  exact (a.sub (b.comp analyticAt_id.neg)).div_const

public lemma skew_deriv (h : AnalyticAt ℂ H 0) (v : ℂ) :
    HasDerivAt (skew (dilate H v)) (deriv H 0*v) 0 := by
  have a : HasDerivAt (dilate H v) (deriv H 0*v) 0 :=
    h.differentiableAt.hasDerivAt.comp_of_eq _
      (by simpa using (hasDerivAt_id' (0:ℂ)).const_mul v) (by simp)
  have m : HasDerivAt (fun z ↦ dilate H v (-z)) (deriv H 0*v*(-1)) 0 :=
    a.comp_of_eq _ (hasDerivAt_id' (0:ℂ)).neg (by simp)
  apply ((a.fun_sub m).div_const 2).congr_deriv
  ring

public lemma difference_data (p : 0 < t) (h : AnalyticOnNhd ℂ H (closedBall 0 (8*t))) :
    AnalyticOnNhd ℂ (difference H t) (closedBall 0 4) ∧
    difference H t 0 = 0 ∧ deriv (difference H t) 0 = 0 := by
  have a := skew_analytic h p (v:=t) (by
    rw [Complex.norm_real,Real.norm_of_nonneg p.le]; linarith)
  have b := skew_analytic h p (v:=2*t) (by
    rw [norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg p.le])
  refine ⟨fun z m ↦ (a z m).sub (b z m).div_const,by simp [difference,skew],?_⟩
  have u := h _ (mem_closedBall_self (by positivity))
  have e := (skew_deriv u t).fun_sub ((skew_deriv u (2*t)).div_const 2)
  exact e.deriv.trans (by ring)

public lemma difference_eq (p : 0 < t) (a : ℂ) (H : ℂ → ℂ) (m : z ∈ band) :
    skew (dilate (normal a H) t) z - skew (dilate (normal a H) (2*t)) z/2 =
      ((768*(1/(1024*t)):ℝ):ℂ)/z + difference H t z := by
  have o := norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 3) m.1)
  have v := Complex.ofReal_ne_zero.mpr p.ne'
  unfold difference skew dilate normal
  push_cast
  simp only [mul_neg,neg_sq,div_neg]
  field_simp
  ring

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
