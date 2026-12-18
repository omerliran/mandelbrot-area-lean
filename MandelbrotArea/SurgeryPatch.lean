module

public import MandelbrotArea.SurgeryAreaFactor
public import MandelbrotArea.SurgeryTransfer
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
# Jacobian accounting on each sheet of a pullback
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Distortion

/-- One injective piece of the map to the plane of the next modification.
The physical scale $s$ bounds the inverse differential on this piece. -/
public structure Patch where
  U : Set ℂ
  φ : ℂ → ℂ
  s : ℝ
  measurable : MeasurableSet U
  finite : volume (φ '' U) ≠ ∞
  nonneg : 0 ≤ s
  diff : ∀ x ∈ U, DifferentiableAt ℝ φ x
  inj : InjOn φ U
  lower : ∀ x ∈ U, Lower (fderiv ℝ φ x) s

@[expose] public def Patch.jacobian (p : Patch) (x : ℂ) :=
  |(fderiv ℝ p.φ x).det|

@[expose] public def Patch.density (p : Patch) (x : ℂ) :=
  p.s^2 * p.U.indicator p.jacobian x

@[expose] public def Patch.cost (p : Patch) :=
  p.s^2 * volume.real (p.φ '' p.U)

namespace Patch
variable (p : Patch)

public lemma jacobian_nonneg (x : ℂ) : 0 ≤ p.jacobian x := abs_nonneg _

public lemma density_nonneg (x : ℂ) : 0 ≤ p.density x :=
  mul_nonneg (sq_nonneg _) (indicator_nonneg (fun y _ ↦ p.jacobian_nonneg y) x)

public lemma area : IntegrableOn p.jacobian p.U ∧
    ∫ x in p.U, p.jacobian x = volume.real (p.φ '' p.U) := by
  have d (x) (m : x ∈ p.U) : HasFDerivWithinAt p.φ (fderiv ℝ p.φ x) p.U x :=
    (p.diff x m).hasFDerivAt.hasFDerivWithinAt
  have b := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume p.measurable
    d p.inj (fun _ ↦ (1:ℝ))).mp (integrableOn_const p.finite)
  have c := integral_image_eq_integral_abs_det_fderiv_smul volume p.measurable
    d p.inj (fun _ ↦ (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at b c
  exact ⟨b,c.symm⟩

public lemma estimate (r : ℝ) : Estimate r p.density p.cost := by
  have u := (integrable_indicator_iff p.measurable).mpr p.area.1
  refine Estimate.mul (κ:=p.U.indicator p.jacobian) ?_ (sq_nonneg p.s)
  have a (x : ℂ) : 0 ≤ p.U.indicator p.jacobian x :=
    indicator_nonneg (fun y _ ↦ p.jacobian_nonneg y) x
  refine ⟨u.integrableOn,Eventually.of_forall a,?_⟩
  refine (setIntegral_le_integral u (Eventually.of_forall a)).trans_eq ?_
  rw [integral_indicator p.measurable,p.area.2]

public lemma incoming (m : x ∈ p.U) : Dilatation (fderiv ℝ p.φ x) (p.density x) := by
  rw [density,indicator_of_mem m]
  exact (p.lower x m).distortion p.nonneg

public lemma disk_bound (v : ℂ) (h : MapsTo p.φ p.U (ball v t)) (l : 0 ≤ t) :
    p.cost ≤ (p.s*t)^2 * π := by
  have a := measureReal_mono (μ:=volume) h.image_subset measure_ball_lt_top.ne
  rw [ball_area _ l] at a
  rw [cost,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

end Patch

end
end MandelbrotArea.Periods.Surgery
