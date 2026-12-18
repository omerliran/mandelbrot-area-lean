module

public import MandelbrotArea.SurgeryFlowFactor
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
# Summing the change in hyperbolic radius over complete cycles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


namespace Model

variable (d : Model c p n U W φ ψ f w)
include d

public theorem lifted (k : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Renorm.disk ∧ MapsTo g Renorm.disk Renorm.disk ∧
    g (w^2) = w^2 ∧
    (∀ z ∈ Renorm.disk, (quad c)^[k*(n+1)] (tailChart c n U ψ z) = tailChart c n U ψ (g z)) ∧
    Core w (g 0) ∧ 0 < gain g 0 ∧
      -Real.log (gain g 0) ≤ 25*k*(1-‖mulAt c p (n+1)‖) +
        48*(Real.log (gap (w^2) (g 0)) - Real.log (gap (w^2) 0)) := by
  induction k with
  | zero =>
    have e : gain id 0 = 1 := by rw [at_zero _ rfl,deriv_id,norm_one]
    exact ⟨id,fun _ _ ↦ analyticAt_id,mapsTo_id _,rfl,by simp,origin w,e.symm ▸ one_pos,
      by simp [e]⟩
  | succ k ih =>
    obtain ⟨g,b,t,r,j,y,q,h⟩ := ih
    have a : AnalyticOnNhd ℂ (Flow.step f) Renorm.disk := fun _ v ↦
      (d.analytic _ v).fun_pow 2
    have v : MapsTo (Flow.step f) Renorm.disk Renorm.disk := fun _ v ↦ disk_square (d.maps v)
    have e : gain (Flow.step f ∘ g) 0 = gain (Flow.step f) (g 0) * gain g 0 :=
      chain (a _ (t Charts.center_mem)) (b _ Charts.center_mem) y.disk
    refine ⟨Flow.step f ∘ g,fun _ l ↦ (a _ (t l)).comp (b _ l),v.comp t,
      by simp only [comp_apply,r,Flow.step,d.marked],?_,d.inside_next y,?_,?_⟩
    · intro z l
      rw [Nat.succ_mul,add_comm,iterate_add_apply,j z l,iterate_succ_apply',
        d.toCharts.tail_equation (t l),comp_apply,Flow.step,d.toCharts.tail_value (d.maps (t l)),
        d.lifts _ (t l)]
    · rw [e]
      exact mul_pos (d.step_pos y) q
    rw [e,Real.log_mul (d.step_pos y).ne' q.ne',comp_apply,Nat.cast_succ]
    linarith only [d.step_log y,h]

end Model

end Flow

end
end MandelbrotArea.Periods.Surgery
