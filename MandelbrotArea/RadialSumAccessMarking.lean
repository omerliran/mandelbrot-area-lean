module

public import MandelbrotArea.RadialSumAccessFamily
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytic marked points for the full satellite transition
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

open NeutralCycle Arc

/-- Every transition multiplier on a given direct child can be
realized by a single analytic choice of the old periodic point. -/
public theorem marking {A B : ↑components} (d : Child A B w k) (t : Contact A B w k F) :
    ∃ g, Family (period A) (extended B) g F := by
  obtain ⟨c,p,f,r,h,u,rfl,s⟩ := d.attached
  obtain ⟨_,L,j,_⟩ := h.scale
  obtain ⟨δ,l⟩ := j.arc h
  rw [central_spec] at l
  have v : Tendsto F (𝓝 1) (𝓝 (mulAt c p (period A))) := t.attachment ▸ t.regular.continuousAt
  have E : ∀ᶠ z in 𝓝 1, system (period A) (f (F z)) = (0,L z) := by
    filter_upwards [v.eventually (ball_mem_nhds _ s.pos),t.near,ball_mem_nhds _ l.pos,
      v.eventually u.eq] with z hz wz kz ez
    exact Prod.ext (sub_eq_zero.mpr ez.1)
      ((s.local_eq hz).symm.trans (wz.trans (l.local_eq kz)))
  obtain ⟨Z,a,y,b⟩ := j.glue h (u.an.comp_of_eq t.regular t.attachment) E
  have i : (NeutralCycle.weight (period A) ∘ Z) =ᶠ[𝓝 1] F := by
    filter_upwards [y,v.eventually u.eq] with z m n
    rw [comp_apply,m]
    exact n.2
  have q := from_attachment (f:=NeutralCycle.weight (period A) ∘ Z)
    (fun z e ↦ (an_weight _ _).comp (a z e)) t.analytic t.regular i
  have H (z) (e : z ∈ ball (0:ℂ) 1) :
      extended B z = (inverseBranch (central B)).g z := restrict _ e
  have G (z) (e : z ∈ ball (0:ℂ) 1) : point (extended B z) (Z z).2 (period A) = (Z z).2 ∧
      mulAt (extended B z) (Z z).2 (period A) = F z := by
    have D := b z e
    rw [system,displacement,Prod.mk.injEq,sub_eq_zero] at D
    rw [H z e,← D.2]
    exact ⟨D.1,q e⟩
  refine ⟨fun z ↦ (Z z).2,period_pos A,
    fun _ e ↦ at_circle B (mem_ball_zero_iff.mp e).le,
    fun z e ↦ analyticAt_snd.comp (a z e),?_,fun z e ↦ (G z e).1,
    fun z e ↦ (G z e).2,t.outside⟩
  intro z e
  rw [H z e]
  exact test_subset _ (layer_graph _ e).1

end Access

end
end MandelbrotArea.Periods.Renorm
