module

public import MandelbrotArea.DistortionData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Truncating the logarithmic potential along absolutely continuous paths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

@[expose] public def collar (a : ℂ) (b d : ℝ) : Set ℂ :=
  {z | dist a z ∈ Icc b d}

@[expose] public def weight (a : ℂ) (b d : ℝ) : ℂ → ℝ :=
  (collar a b d).indicator fun z ↦ (dist a z)⁻¹

@[expose] public def cap (a : ℂ) (b d : ℝ) (z : ℂ) : ℝ :=
  min (max (dist a z) b) d

@[expose] public def potential (a : ℂ) (b d : ℝ) (z : ℂ) : ℝ :=
  Real.log (cap a b d z)

public lemma collar_measurable (a : ℂ) (b d : ℝ) : MeasurableSet (collar a b d) :=
  (measurable_const.dist measurable_id) measurableSet_Icc

public lemma weight_measurable (a : ℂ) (b d : ℝ) : Measurable (weight a b d) :=
  ((measurable_const.dist measurable_id).inv).indicator (collar_measurable _ _ _)

public lemma weight_nonneg (a : ℂ) (b d : ℝ) (z : ℂ) : 0 ≤ weight a b d z :=
  indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr dist_nonneg) z

public lemma cap_lipschitz (a : ℂ) (b d : ℝ) : LipschitzWith 1 (cap a b d) :=
  ((LipschitzWith.dist_right a).max_const b).min_const d

public lemma cap_lower (a : ℂ) (bd : b ≤ d) (z : ℂ) : b ≤ cap a b d z :=
  le_min (le_max_right ..) bd

public lemma potential_low (bd : b ≤ d) (h : dist a z ≤ b) :
    potential a b d z = Real.log b := by
  simp [potential,cap,max_eq_right h,min_eq_left bd]

public lemma potential_high (h : d ≤ dist a z) :
    potential a b d z = Real.log d := by
  simp [potential,cap,min_eq_right (h.trans (le_max_left _ b))]

private lemma log_dist_aux (hb : 0 < b) (hy : b ≤ v) (h : v ≤ u) :
    dist (Real.log u) (Real.log v) ≤ b⁻¹ * dist u v := by
  have hv := hb.trans_le hy
  have hu := hv.trans_le h
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv h)),
    ← Real.log_div hu.ne' hv.ne',Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  calc
    _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = v⁻¹ * (u - v) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hb hy) (sub_nonneg.mpr h)

public lemma log_lipschitz (hb : 0 < b) :
    LipschitzOnWith ⟨b⁻¹,by positivity⟩ Real.log (Ici b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rcases le_total v u with h|h
  · exact log_dist_aux hb hv h
  · rw [dist_comm,dist_comm u]
    exact log_dist_aux hb hu h

public lemma potential_ac (a : ℂ) (hb : 0 < b) (bd : b ≤ d)
    (hγ : AbsolutelyContinuousOnInterval γ p q) :
    AbsolutelyContinuousOnInterval (potential a b d ∘ γ) p q :=
  (log_lipschitz hb).comp_absolutelyContinuousOnInterval
    (fun _ _ ↦ cap_lower a bd _)
    ((cap_lipschitz a b d).comp_absolutelyContinuousOnInterval hγ)

public lemma deriv_cap_le (hγ : HasDerivAt γ w t)
    (hc : DifferentiableAt ℝ (cap a b d ∘ γ) t) :
    |deriv (cap a b d ∘ γ) t| ≤ ‖w‖ := by
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hc.hasDerivAt).norm
    (hasDerivAt_iff_tendsto_slope.mp hγ).norm
  filter_upwards with u
  rw [slope_def_module,slope_def_module,norm_smul,norm_smul,← dist_eq_norm,← dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using (cap_lipschitz a b d).dist_le_mul (γ u) (γ t)

/-- On the two cutoff circles differentiability is only used along the path.
Away from the closed annulus the truncated potential is locally constant. -/
public lemma deriv_potential_le (hb : 0 < b) (bd : b ≤ d) (hγ : HasDerivAt γ w t)
    (hc : DifferentiableAt ℝ (cap a b d ∘ γ) t) :
    |deriv (potential a b d ∘ γ) t| ≤ weight a b d (γ t) * ‖w‖ := by
  have hh : ContinuousAt (fun u ↦ dist a (γ u)) t :=
    continuousAt_const.dist hγ.continuousAt
  have nn := mul_nonneg (weight_nonneg a b d (γ t)) (norm_nonneg w)
  rcases lt_or_ge (dist a (γ t)) b with lt|lo
  · have e : potential a b d ∘ γ =ᶠ[𝓝 t] fun _ ↦ Real.log b := by
      filter_upwards [hh.eventually (gt_mem_nhds lt)] with u hu
      exact potential_low bd (le_of_lt hu)
    simpa only [e.deriv_eq,deriv_const',abs_zero] using nn
  rcases lt_or_ge d (dist a (γ t)) with lt|hi
  · have e : potential a b d ∘ γ =ᶠ[𝓝 t] fun _ ↦ Real.log d := by
      filter_upwards [hh.eventually (lt_mem_nhds lt)] with u hu
      exact potential_high (le_of_lt hu)
    simpa only [e.deriv_eq,deriv_const',abs_zero] using nn
  have m : γ t ∈ collar a b d := ⟨lo,hi⟩
  have cp : (cap a b d ∘ γ) t = dist a (γ t) := by
    simp [cap,max_eq_left lo,min_eq_left hi]
  have eq : deriv (potential a b d ∘ γ) t =
      deriv (cap a b d ∘ γ) t / (cap a b d ∘ γ) t :=
    (hc.hasDerivAt.log (by rw [cp]; exact (hb.trans_le lo).ne')).deriv
  rw [eq,weight,indicator_of_mem m,cp,abs_div,abs_of_nonneg dist_nonneg,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (deriv_cap_le hγ hc) (by positivity)

end
end MandelbrotArea.Periods.Distortion
