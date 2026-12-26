module

public import MandelbrotArea.StationaryLocalPole
import MandelbrotArea.StationaryMovingPole
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.NormNum

/-!
# Principal parts at limiting marks

The coefficient of the simple pole uses the second derivative of the
displacement evaluated at a moving mark. Two applications of local
uniform derivative convergence allow passage to that moving point.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q v : ℂ → ℂ} {d : ℝ}

/-- Both principal coefficients pass to every limiting mark, including
when the reciprocal normalization tends to zero. -/
public theorem principal_limit
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 d))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (av : Differentiable ℂ v) {x : ℂ} (m : x ∈ E A U) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ z in 𝓝[≠] x,
      q z = f z + (d:ℂ)/(z-x)^2 + (-deriv (deriv v) x * (d:ℂ))/(z-x) := by
  have rp : (0:ℝ) < 1/64 := by norm_num
  have sub : ball x (1/64) \ {x} ⊆ (E A U)ᶜ := fun _ hz k ↦
    (E_separated k m hz.2).not_gt ((mem_ball.mp hz.1).trans (by norm_num))
  obtain ⟨b,hb,tb⟩ := m
  have within : Tendsto b (U : Filter ι) (𝓝[univ] x) := by rwa [nhdsWithin_univ]
  have first := conv.deriv (Eventually.of_forall fun i ↦ (A i).v_entire.differentiableOn)
    isOpen_univ
  have second := first.deriv (Eventually.of_forall fun i ↦
    (A i).v_entire.deriv.differentiableOn) isOpen_univ
  have slope := second.tendsto_comp
    (av.deriv.deriv.continuous.continuousOn _ (mem_univ _)) (mem_univ _) within
  have tm := Sample.complex_limit (A := fun i ↦ (A i).toSample) mu
  have ta : Tendsto (fun i ↦ ((A i).α : ℂ)) (U : Filter ι) (𝓝 (d:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp td
  have residue : Tendsto
      (fun i ↦ -deriv (deriv (A i).v) (b i) / (A i).μ * ((A i).α : ℂ))
      (U : Filter ι) (𝓝 (-deriv (deriv v) x * (d:ℂ))) := by
    have lim := (slope.neg.div tm one_ne_zero).mul ta
    rwa [div_one] at lim
  obtain ⟨f,an,eq⟩ := moving_pole rp tb residue ta (t.mono sub) (by
    filter_upwards [hb,tb.eventually (ball_mem_nhds x rp)] with i hi near
    obtain ⟨j,hj,e⟩ := hi
    rw [← e] at near ⊢
    exact (A i).local_pole hj (mem_ball.mp near))
  refine ⟨f,an x (mem_ball_self (half_pos rp)),?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos rp)),
    self_mem_nhdsWithin] with z hz ne
  exact eq z hz ne

end MandelbrotArea.Periods.Stationary.Focus
