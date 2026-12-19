module

public import MandelbrotArea.RadialSumCutArcContact
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Two circular strips detecting an arbitrary initial segment of the positive ray
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

@[expose] public def center (t : ℝ) (n : ℕ) : ℂ := t/2 + n*Complex.I
@[expose] public def width (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
@[expose] public def outer (t : ℝ) (n : ℕ) (h : ℝ) := Real.sqrt (‖center t n‖^2+h)
@[expose] public def ramp (t : ℝ) (n : ℕ) (z : ℂ) := 2*n*z.im + t*z.re - ‖z‖^2
@[expose] public def step (n : ℕ) (b : ℝ) :=
  (max (b+width n) 0 - max b 0) / width n
@[expose] public def mask (t : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ↑(step n (ramp t n z) - step n (ramp 0 n z))
@[expose] public def interval (t : ℝ) (z : ℂ) :=
  if z.im=0 ∧ 0<z.re ∧ z.re≤t then (1:ℂ) else 0

public lemma width_pos (n : ℕ) : 0 < width n := by unfold width;positivity

public theorem width_zero : Tendsto width atTop (𝓝 0) :=
  (tendsto_atTop_mono (fun _ : ℕ ↦ le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop

public lemma width_small (n : ℕ) : width n ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by simp)

public lemma step_full (n : ℕ) (e : 0 ≤ t) : step n t = 1 := by
  rw [step,max_eq_left (add_nonneg e (width_pos n).le),max_eq_left e,
    add_sub_cancel_left,div_self (width_pos n).ne']

public lemma step_empty (e : t+width n ≤ 0) : step n t = 0 := by
  rw [step,max_eq_right e,max_eq_right (by linarith [width_pos n] : t ≤ 0)]
  simp

public lemma step_bound (n : ℕ) (t : ℝ) : step n t ∈ Icc 0 1 := by
  rcases le_total 0 t with y|y
  · rw [step_full n y];simp
  rcases le_total (t+width n) 0 with b|b
  · rw [step_empty b];simp
  rw [step,max_eq_right y,max_eq_left b,sub_zero]
  exact ⟨div_nonneg b (width_pos n).le,(div_le_one (width_pos n)).mpr (by linarith)⟩

public theorem mask_bound (t : ℝ) (n : ℕ) (z : ℂ) : ‖mask t n z‖ ≤ 1 := by
  rw [mask,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨a,b⟩ := step_bound n (ramp t n z)
  obtain ⟨c,d⟩ := step_bound n (ramp 0 n z)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

public lemma mask_cont (t : ℝ) (n : ℕ) : Continuous (mask t n) := by
  unfold mask step ramp
  have y := (width_pos n).ne'
  fun_prop

public lemma subtract (t : ℝ) (n : ℕ) (z : ℂ) (e : 0 ≤ h) :
    outer t n h ^ 2 - ‖z-center t n‖^2 = ramp t n z + h := by
  rw [outer,Real.sq_sqrt (by positivity),ramp]
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    center]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

public lemma high (e : 0 < z.im) (t : ℝ) :
    ∀ᶠ n in atTop, step n (ramp t n z) = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((‖z‖^2-t*z.re)/(2*z.im)))] with n h
  exact step_full _ (by rw [ramp];linarith [(div_le_iff₀ (by positivity : 0 < 2*z.im)).mp h])

public lemma low (e : z.im < 0) (t : ℝ) :
    ∀ᶠ n in atTop, step n (ramp t n z) = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((t*z.re-‖z‖^2+1)/(-2*z.im)))] with n h
  apply step_empty
  rw [ramp]
  linarith [(div_le_iff₀ (by linarith : 0 < -2*z.im)).mp h,width_small n]

public lemma real (e : z.im=0) (t : ℝ) :
    ∀ᶠ n in atTop, step n (ramp t n z) =
      if z.re^2 ≤ t*z.re then 1 else 0 := by
  have b (n) : ramp t n z = t*z.re-z.re^2 := by
    rw [ramp,e,mul_zero,zero_add,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,e]
    ring
  split
  next h => exact Eventually.of_forall fun n ↦ by rw [b,step_full n (sub_nonneg.mpr h)]
  next h =>
    filter_upwards [width_zero.eventually (gt_mem_nhds (sub_pos.mpr (lt_of_not_ge h)))] with n y
    rw [b]
    apply step_empty
    linarith

public theorem detects (d : 0 ≤ t) (z : ℂ) :
    (fun n ↦ mask t n z) =ᶠ[atTop] fun _ ↦ interval t z := by
  rcases lt_trichotomy z.im 0 with e|e|e
  · filter_upwards [low e t,low e 0] with n a b
    simp [mask,a,b,interval,e.ne]
  · filter_upwards [real e t,real e 0] with n a b
    rw [mask,a,b,interval]
    rcases lt_trichotomy z.re 0 with u|u|u
    · have i : ¬z.re^2 ≤ t*z.re :=
        (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos d u.le) (sq_pos_of_ne_zero u.ne)).not_ge
      simp [i,u.not_gt,(sq_pos_of_ne_zero u.ne).not_ge]
    · simp [u]
    have i : z.re^2 ≤ t*z.re ↔ z.re ≤ t := by rw [sq,mul_le_mul_iff_left₀ u]
    simp [e,u,i,(sq_pos_of_pos u).not_ge,apply_ite]
  filter_upwards [high e t,high e 0] with n a b
  simp [mask,a,b,interval,e.ne']

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
