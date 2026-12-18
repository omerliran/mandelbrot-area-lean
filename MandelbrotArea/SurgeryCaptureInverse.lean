module

public import MandelbrotArea.SurgeryCaptureRadius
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
# A regular inverse branch of any number of full periods is again a basin disk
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


public theorem inverse (d : BasinDisk c p n g U) (s : ReturnJet.Phase c p n)
    (e : ∀ i < (n+1)*k, critical i c ∉ g '' Renorm.disk) :
    ∃ f W, BasinDisk c p n f W ∧ ‖mulAt c p (n+1)‖^k*‖deriv f 0‖ = ‖deriv g 0‖ := by
  obtain ⟨f,a,l,r⟩ := regular_lift d.chart.analytic e le_rfl
    ((fixed s k).trans d.at_zero.symm)
  have t : AnalyticOnNhd ℂ ((quad c)^[n+1] ∘ f) Renorm.disk :=
    fun _ v ↦ (iterate_entire c (n+1) _ (mem_univ _)).comp (a _ v)
  have y : MapsTo ((quad c)^[(n+1)*k] ∘ (quad c)^[n+1] ∘ f) Renorm.disk U := by
    intro z h
    rw [comp_apply,comp_apply,← iterate_add_apply,Nat.add_comm,iterate_add_apply,r z h]
    exact d.stable (d.chart.bij.mapsTo h)
  have b := on_sheet d.chart a r t (by rw [comp_apply,l,s.cycle.fix]) y
  refine ⟨f,f '' Renorm.disk,⟨lift_chart d.chart a r,l,?_,?_⟩,?_⟩
  · rintro _ ⟨z,h,rfl⟩
    exact b h
  · rintro _ ⟨z,h,rfl⟩
    apply (Approaches.back k).mp
    rw [← iterate_mul,r z h]
    exact d.basin _ (d.chart.bij.mapsTo h)
  have t : (quad c)^[(n+1)*k] ∘ f =ᶠ[𝓝 0] g := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with z b using r z b
  have u := t.deriv_eq
  rw [deriv_comp _ (state _ _ _).2.differentiableAt
    (a _ Charts.center_mem).differentiableAt,l,(state c p _).2.deriv] at u
  rw [← norm_pow,← weight s,← norm_mul,mulAt,u]

end Capture

end
end MandelbrotArea.Periods.Surgery
