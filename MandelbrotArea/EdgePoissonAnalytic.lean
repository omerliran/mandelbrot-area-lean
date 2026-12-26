module

public import MandelbrotArea.EdgePoissonBasic

/-!
# The Poisson average as the real part of a holomorphic function
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Faber.Noise

variable {R : ℝ} {h₁ : ℂ → ℝ}

/-- Integrating the Herglotz–Riesz kernel against the real boundary data
produces an analytic function throughout the open disk. -/
public theorem smooth_real (p : 0 < R) (l : ContinuousOn h₁ (sphere 0 R)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R) ∧
      EqOn (smooth R h₁) (fun z => (G z).re) (ball 0 R) := by
  have h : CircleIntegrable (fun z => (h₁ z : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp_continuousOn l).circleIntegrable p.le
  have off (z : ℂ) (i : z ∈ ball 0 R) : z ∉ sphere 0 |R| := by
    rw [abs_of_pos p]
    exact fun j => (mem_ball_zero_iff.mp i).ne (mem_sphere_zero_iff_norm.mp j)
  refine ⟨_,(analyticOnNhd_circleAverage_herglotzRieszKernel_smul h).mono
    (fun z i => off z i),?_⟩
  intro z i
  have e := re_circleAverage_herglotzRieszKernel_smul (l.circleIntegrable p.le) (off z i)
  rw [← poissonKernel_eq_re_herglotzRieszKernel] at e
  exact e.symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
