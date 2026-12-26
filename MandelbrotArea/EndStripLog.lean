module

public import MandelbrotArea.EndStripBasic
import Ray.Analytic.Analytic
import Ray.Dynamics.Multiple

/-!
# Continuous logarithms for lifting an annular collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ} {C P : ℂ → ℂ} {R ε : ℝ} {x : ℂ}

/-- Removing the simple zero at the chart center leaves a nonvanishing
divided difference on the whole chart disk. -/
public theorem Port.logarithm (k : Port U C R ε) :
    ∃ f : ℂ → ℂ, ContinuousOn f (ball 0 R) ∧ ∀ z ∈ ball 0 R, z * Complex.exp (f z) = C z - C 0 := by
  have s : IsSimplyConnected (ball (0:ℂ) R) := by
    have := (convex_ball (0:ℂ) R).contractibleSpace ⟨_,k.center⟩
    unfold IsSimplyConnected
    infer_instance
  have d : AnalyticOnNhd ℂ (dslope C 0) (ball 0 R) := fun z i ↦ (k.analytic z i).dslope
  have eq (z : ℂ) : z * dslope C 0 z = C z - C 0 := by
    simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope C 0 z
  have v : 0 ∉ dslope C 0 '' ball 0 R := by
    rintro ⟨z,i,e⟩
    have h := eq z
    rw [e,mul_zero] at h
    have zero := k.inj i k.center (sub_eq_zero.mp h.symm)
    rw [zero,dslope_same] at e
    exact k.inj.deriv_ne_zero isOpen_ball k.center (k.analytic _ k.center) e
  obtain ⟨f,c,h⟩ := Complex.exists_continuousOn_eqOn_exp_comp s isOpen_ball d.continuousOn v
  exact ⟨f,c,fun z i ↦ (congrArg (z * ·) (h i)).trans (eq z)⟩

public theorem Projection.logarithm (p : Projection U P) (a : x ∉ U) :
    ∃ f : ℂ → ℂ, ContinuousOn f disk ∧ ∀ z ∈ disk, Complex.exp (f z) = P z - x := by
  have c : ContinuousOn (fun z ↦ P z - x) disk := p.analytic.continuousOn.sub continuousOn_const
  have v : 0 ∉ (fun z ↦ P z - x) '' disk := by
    rintro ⟨z,i,e⟩
    exact a ((sub_eq_zero.mp e) ▸ p.into i)
  obtain ⟨f,d,h⟩ := Complex.exists_continuousOn_eqOn_exp_comp disk_simple open_disk c v
  exact ⟨f,d,fun _ i ↦ h i⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
