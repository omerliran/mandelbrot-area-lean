module

public import MandelbrotArea.QuadBandProjection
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
# A paired annulus test independent of the analytic odd part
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

public lemma probe_bound (e : 0 ≤ ε) (m : z ∈ band) :
    ‖(ε:ℂ)*probe z‖ ≤ 8*ε := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg e,mul_comm 8]
  apply mul_le_mul_of_nonneg_left _ e
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_conj]
  linarith only [show ‖z‖ < 4 from m.2]

public lemma signal_point (e : 0 ≤ ε) (l : 8*ε ≤ 1) (m : z ∈ band)
    (p : ‖symmetric F z - 1‖ ≤ ε) (q : ‖symmetric G z - 1‖ ≤ ε)
    (w : skew F z - skew G z/2 = a/z + H z) :
    2*ε*(test a H z).re ≤ Cutoff.loss F z + Cutoff.loss G z + 386*ε^2 := by
  have j : ((ε:ℂ)*probe z).re = 0 := by simp [probe]
  have b := projection e l j (probe_bound e m) p
  have c := projection e l (v:=-((ε:ℂ)*probe z)) (by simp [j])
    (by rw [norm_neg]; exact probe_bound e m) q
  have h : (ε:ℂ)*test a H z = (ε:ℂ)*probe z*skew F z +
      (-((ε:ℂ)*probe z))*skew G z / 2 := by
    rw [test,← w]
    ring
  have r := congrArg Complex.re h
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re,Complex.div_ofNat_re] at r
  linarith only [b,c,r,loss_nonneg G z,sq_nonneg ε]

public lemma area : volume.real band = 7*π := by
  have k := band_constant (F:=fun _ ↦ (1:ℂ)) (a:=1) continuousOn_const
    (fun r _ ↦ Real.circleAverage_const _ _ _)
  rw [setIntegral_const,Complex.real_smul,Complex.real_smul,mul_one,mul_one] at k
  exact Complex.ofReal_injective k

public theorem signal (e : 0 < ε) (l : 8*ε ≤ 1)
    (u : IntegrableOn (Cutoff.loss F) band) (v : IntegrableOn (Cutoff.loss G) band)
    (d : AnalyticOnNhd ℂ H (closedBall 0 4)) (y : H 0 = 0) (j : deriv H 0 = 0)
    (p : ∀ z ∈ band, ‖symmetric F z - 1‖ ≤ ε)
    (q : ∀ z ∈ band, ‖symmetric G z - 1‖ ≤ ε)
    (w : ∀ z ∈ band, skew F z - skew G z/2 = ((768*ε:ℝ):ℂ)/z + H z) :
    7168*π*ε^2 ≤ (∫ z in band, Cutoff.loss F z) + ∫ z in band, Cutoff.loss G z := by
  let a : ℂ := ↑(768*ε)
  have k : IntegrableOn (test a H) band :=
    ((test_continuous d _).integrableOn_compact closedBand_compact).mono_set band_closure
  have t : IntegrableOn (fun z ↦ (test a H z).re) band := k.re
  have f : IntegrableOn (fun _ ↦ 386*ε^2) band :=
    (continuousOn_const.integrableOn_compact closedBand_compact).mono_set band_closure
  have s : IntegrableOn (fun z ↦ Cutoff.loss F z + Cutoff.loss G z) band := u.add v
  have b : (∫ z in band, 2*ε*(test a H z).re) ≤
      ∫ z in band, Cutoff.loss F z + Cutoff.loss G z + 386*ε^2 :=
    setIntegral_mono_on (t.const_mul _) (s.add f) band_measurable
      (fun _ m ↦ signal_point e.le l m (p _ m) (q _ m) (w _ m))
  have o : (∫ z in band, (test a H z).re) = 7*π*(768*ε) := by
    rw [show (∫ z in band, (test a H z).re) = (∫ z in band, test a H z).re from
      Complex.reCLM.integral_comp_comm k,read d y j,Complex.smul_re,smul_eq_mul]
    simp [a]
  rw [integral_const_mul,o,integral_add s f,integral_add u v,setIntegral_const,area,
    smul_eq_mul] at b
  linarith only [b,show 0 ≤ π*ε^2 by positivity]

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
