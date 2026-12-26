module

public import MandelbrotArea.StripWindingBasic
import Ray.Dynamics.Multiple

/-!
# Continuous logarithms of the chart and strip derivatives
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U V : Set ℂ} {P C f : ℂ → ℂ} {R ε : ℝ} {L₀ R₀ : ℂ}

private theorem speed_log_of_reg (s : IsSimplyConnected V) (o : IsOpen V)
    (a : AnalyticOnNhd ℂ f V) (q : ∀ z ∈ V, deriv f z ≠ 0) :
    ∃ L : ℂ → ℂ, LogOf V (deriv f) L := by
  have n : 0 ∉ deriv f '' V := by
    rintro ⟨z,i,e⟩
    exact q z i e
  obtain ⟨L,c,h⟩ := Complex.exists_continuousOn_eqOn_exp_comp s o a.deriv.continuousOn n
  exact ⟨L,c,fun _ i ↦ h i⟩

public theorem Port.speed_log (d : Port U C R ε) :
    ∃ J : ℂ → ℂ, LogOf (ball 0 R) (deriv C) J := by
  have s : IsSimplyConnected (ball (0:ℂ) R) := by
    let _ := (convex_ball (0:ℂ) R).contractibleSpace ⟨_,d.center⟩
    exact SimplyConnectedSpace.ofContractible _
  exact speed_log_of_reg s isOpen_ball d.analytic
    (fun z i ↦ d.inj.deriv_ne_zero isOpen_ball i (d.analytic z i))

public theorem Ends.speed_log (d : Ends L₀ R₀) (p₀ : Projection U P) (o : IsOpen U) :
    ∃ L : ℂ → ℂ, LogOf (band 1) (deriv (projectStrip P L₀ R₀)) L :=
  speed_log_of_reg (band_simple zero_lt_one) (band_open 1) (d.project_reg p₀)
    (fun _ i ↦ d.strip_ne p₀ o i)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
