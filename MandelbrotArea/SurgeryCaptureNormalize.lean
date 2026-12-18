module

public import MandelbrotArea.SurgeryCaptureInverse
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Every concentric subdisk is stable in a periodic-point chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


namespace Large

variable (d : Large c p n g U)
include d

public theorem normalize (k : ℕ) :
    ∃ f, AnalyticOnNhd ℂ f Renorm.disk ∧ MapsTo f Renorm.disk Renorm.disk ∧ f 0 = 0 ∧
      deriv f 0 = mulAt c p (n+1)^k ∧
      ∀ z ∈ Renorm.disk, g (f z) = (quad c)^[(n+1)*k] (g z) := by
  have a : AnalyticOnNhd ℂ ((quad c)^[(n+1)*k] ∘ g) Renorm.disk := fun _ h ↦
    (iterate_entire _ _ _ (mem_univ _)).comp (d.chart.analytic _ h)
  have m : MapsTo ((quad c)^[(n+1)*k] ∘ g) Renorm.disk U := by
    rw [iterate_mul]
    exact (d.stable.iterate k).comp d.chart.bij.mapsTo
  obtain ⟨f,b,t,r⟩ := factor_chart d.chart a m
  have h : f 0 = 0 := by
    apply d.chart.bij.injOn (t Charts.center_mem) Charts.center_mem
    rw [r _ Charts.center_mem,comp_apply,d.at_zero,fixed d.phase]
  refine ⟨f,b,t,h,?_,r⟩
  have o : g ∘ f =ᶠ[𝓝 0] ((quad c)^[(n+1)*k] ∘ g) := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with z v using r z v
  have e := o.deriv_eq
  rw [deriv_comp _ (d.chart.analytic _ (t Charts.center_mem)).differentiableAt
    (b _ Charts.center_mem).differentiableAt,h,
    deriv_comp _ (state _ _ _).2.differentiableAt
      (d.chart.analytic _ Charts.center_mem).differentiableAt,d.at_zero,
    (state c p _).2.deriv] at e
  apply mul_left_cancel₀ (norm_pos_iff.mp d.pos)
  rw [e,← weight d.phase,mul_comm _ (mulAt _ _ _)]
  rfl

public lemma stable_inner (h : r ≤ 1) :
    MapsTo ((quad c)^[n+1]) (g '' ball 0 r) (g '' ball 0 r) := by
  obtain ⟨f,a,m,e,_,q⟩ := d.normalize 1
  rintro _ ⟨z,k,rfl⟩
  have l : z ∈ Renorm.disk := ball_subset_ball h k
  have w := Complex.norm_le_norm_of_mapsTo_ball a.differentiableOn
    (m.mono_right ball_subset_closedBall) e (mem_ball_zero_iff.mp l)
  exact ⟨f z,mem_ball_zero_iff.mpr (w.trans_lt (mem_ball_zero_iff.mp k)),
    by simpa only [mul_one] using q z l⟩

end Large

end Capture

end
end MandelbrotArea.Periods.Surgery
