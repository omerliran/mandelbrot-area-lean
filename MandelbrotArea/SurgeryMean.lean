module

public import MandelbrotArea.SurgeryTransfer
public import MandelbrotArea.PushBandPolar
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Schwarz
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
# The disk mean for bounded analytic functions, up to the open boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Mean

public lemma integrable (u : ContinuousOn f (ball 0 R)) (b : ∀ z ∈ ball 0 R, ‖f z‖ ≤ B) :
    IntegrableOn f (ball 0 R) := by
  have d : IntegrableOn (fun _ : ℂ ↦ B) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  exact Integrable.mono' d (u.aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall b))

public lemma polar (u : ContinuousOn f (ball 0 R)) (b : ∀ z ∈ ball 0 R, ‖f z‖ ≤ B) :
    (∫ z in ball 0 R, f z) =
      ∫ r in Ioo (0:ℝ) R, r • ∫ t in Ioo (-π) π, f (circleMap 0 r t) := by
  let W : ℝ × ℝ → ℂ := fun p ↦ p.1 • f (circleMap 0 p.1 p.2)
  let U := Ioo (0:ℝ) R ×ˢ Ioo (-π) π
  have y (p : ℝ × ℝ) (m : p ∈ U) : circleMap 0 p.1 p.2 ∈ ball 0 R := by
    rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos m.1.1]
    exact m.1.2
  have a : ContinuousOn W U := by
    refine continuousOn_fst.smul (u.comp ?_ (show MapsTo (fun p : ℝ × ℝ ↦
      circleMap 0 p.1 p.2) U (ball 0 R) from fun _ m ↦ y _ m))
    simp only [circleMap_zero]
    exact Continuous.continuousOn (by fun_prop)
  have v : IntegrableOn (fun _ ↦ R * B) U (volume.prod volume) :=
    (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have mU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have d : IntegrableOn W U (volume.prod volume) := by
    refine Integrable.mono' v (a.aestronglyMeasurable mU)
      ((ae_restrict_iff' mU).mpr (Eventually.of_forall ?_))
    intro p m
    rw [show W p = _ from rfl,norm_smul,Real.norm_of_nonneg m.1.1.le]
    exact mul_le_mul m.1.2.le (b _ (y p m)) (norm_nonneg _) (m.1.1.trans m.1.2).le
  rw [← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have e : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ball 0 R).indicator f (Complex.polarCoord.symm p) =
        (Iio R ×ˢ univ).indicator W p := by
    intro p m
    have l : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      simp [circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [l,W,indicator,mem_ball_zero_iff,norm_circleMap_zero,
      abs_of_pos (show 0 < p.1 from m.1),mem_prod,mem_univ,and_true,mem_Iio]
    split <;> simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e,
    setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
  have eq : Ioi (0:ℝ) ×ˢ Ioo (-π) π ∩ Iio R ×ˢ univ = U := by
    ext ⟨r,t⟩
    simp [U]
    tauto
  rw [eq,Measure.volume_eq_prod,setIntegral_prod W d]
  simp only [W,integral_smul]

public lemma disk (p : 0 ≤ R) (u : AnalyticOnNhd ℂ f (ball 0 R))
    (b : ∀ z ∈ ball 0 R, ‖f z‖ ≤ B) :
    (∫ z in ball 0 R, f z) = (R^2*π) • f 0 := by
  have m (r) (v : r ∈ Ioo (0:ℝ) R) : Real.circleAverage f 0 r = f 0 := by
    apply DiffContOnCl.circleAverage
    apply DifferentiableOn.diffContOnCl
    rw [abs_of_pos v.1]
    exact u.differentiableOn.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball v.2))
  rw [polar u.continuousOn b,setIntegral_congr_fun (g:=fun r ↦ r • (2*π) • f 0)
    measurableSet_Ioo (fun r h ↦ by rw [Pushforward.circle_constant (m r h)]),integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le p,integral_id,smul_smul]
  congr 1
  ring

public lemma real (p : 0 ≤ R) (u : AnalyticOnNhd ℂ f (ball 0 R))
    (b : ∀ z ∈ ball 0 R, ‖f z‖ ≤ B) (h : f 0 = 1) :
    (∫ z in ball 0 R, (f z).re) = R^2*π := by
  rw [show (∫ z in ball 0 R, (f z).re) = (∫ z in ball 0 R, f z).re
      from integral_re (integrable u.continuousOn b),disk p u b,h]
  simp only [Complex.real_smul,mul_one,Complex.ofReal_re]

end Mean

end
end MandelbrotArea.Periods.Surgery
