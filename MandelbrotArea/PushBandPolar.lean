module

public import MandelbrotArea.PushBand
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Reading a constant circle average on an annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

@[expose] public def closedBand := {z : ℂ | ‖z‖ ∈ Icc (3:ℝ) 4}

public lemma closedBand_compact : IsCompact closedBand := by
  refine (isCompact_closedBall (0:ℂ) 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  exact fun z e ↦ mem_closedBall_zero_iff.mpr e.2

public lemma band_closure : band ⊆ closedBand := fun _ t ↦ Ioo_subset_Icc_self t

public lemma circle_constant (h : Real.circleAverage F 0 r = a) :
    (∫ t in Ioo (-π) π, F (circleMap 0 r t)) = (2*π) • a := by
  rw [Real.circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun t ↦ F (circleMap 0 r t)),zero_add,
    show 2*π+-π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at h
  rw [← h,smul_inv_smul₀ (by positivity : 2*π ≠ 0)]

public lemma band_polar (h : ContinuousOn F closedBand) :
    (∫ z in band, F z) =
      ∫ r in Ioo (3:ℝ) 4, r • ∫ t in Ioo (-π) π, F (circleMap 0 r t) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ p.1 • F (circleMap 0 p.1 p.2)
  have a : ContinuousOn f (Icc 3 4 ×ˢ Icc (-π) π) := by
    refine continuousOn_fst.smul (h.comp ?_ ?_)
    · simp only [circleMap_zero];exact Continuous.continuousOn (by fun_prop)
    · intro p m
      change ‖circleMap 0 p.1 p.2‖ ∈ Icc (3:ℝ) 4
      rw [norm_circleMap_zero,abs_of_pos (show 0 < p.1 by linarith [m.1.1])]
      exact m.1
  have u := (a.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (μ:=volume.prod volume)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator band_measurable,← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have e : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • band.indicator F (Complex.polarCoord.symm p) =
        (Ioo 3 4 ×ˢ univ).indicator f p := by
    intro p m
    have l : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      simp [circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [l,f,indicator,band,mem_ofPred_eq,norm_circleMap_zero,
      abs_of_pos (show 0 < p.1 from m.1),mem_prod,mem_univ,and_true]
    split <;> simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e,
    setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  have eq : Ioi (0:ℝ) ×ˢ Ioo (-π) π ∩ Ioo 3 4 ×ˢ univ = Ioo 3 4 ×ˢ Ioo (-π) π := by
    ext ⟨r,t⟩;simp;grind
  rw [eq,Measure.volume_eq_prod,setIntegral_prod f u]
  simp only [f,integral_smul]

public lemma band_constant (h : ContinuousOn F closedBand)
    (d : ∀ r ∈ Ioo (3:ℝ) 4, Real.circleAverage F 0 r = a) :
    (∫ z in band, F z) = (7*π) • a := by
  rw [band_polar h,setIntegral_congr_fun (g := fun r ↦ r • (2*π) • a)
    measurableSet_Ioo (fun r t ↦ by rw [circle_constant (d r t)]),integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 4),
    integral_id,smul_smul]
  congr 1
  ring

end
end MandelbrotArea.Periods.Pushforward
