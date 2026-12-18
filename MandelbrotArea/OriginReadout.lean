module

public import MandelbrotArea.SmallChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reading the last chart

The image statement is pointwise. Holomorphy of the coordinate
output follows from the local inverse and needs no regularity of
any intermediate choices.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {z : ℂ} {r : ℝ} {f g : ℂ → ℂ}

@[expose] public def readout (g f : ℂ → ℂ) := invFunOn g disk ∘ f

public structure Near (r : ℝ) (g f : ℂ → ℂ) : Prop where
  pos : 0 < r
  source : AnalyticOnNhd ℂ f (ball 0 r)
  hol : AnalyticOnNhd ℂ g disk
  inj : InjOn g disk
  initial : g 0 = 0
  hit : ∀ z : ℂ, ‖z‖ < r → ∃ x ∈ disk, ‖z-x‖ ≤ r/4 ∧ g x = f z

namespace Near

variable (h : Near r g f)
include h

public lemma identify (b : z ∈ ball (0:ℂ) r) :
    g (readout g f z) = f z ∧ ‖z-readout g f z‖ ≤ r/4 := by
  obtain ⟨x,u,k,e⟩ := h.hit _ (mem_ball_zero_iff.mp b)
  have t : readout g f z = x := by
    rw [readout,comp_apply,← e]
    exact h.inj.leftInvOn_invFunOn u
  rw [t]
  exact ⟨e,k⟩

public theorem small : Small r (readout g f) := by
  refine ⟨h.pos,fun w hw ↦ ?_,fun _ hv ↦ (h.identify hv).2⟩
  obtain ⟨x,u,_,e⟩ := h.hit _ (mem_ball_zero_iff.mp hw)
  have k := inverse_analytic isOpen_ball h.inj u (h.hol _ u)
  rw [e] at k
  exact k.comp (h.source _ hw)

public theorem zero : ∃ z : ℂ, ‖z‖ ≤ r/4 ∧ f z = 0 := by
  obtain ⟨x,b,e⟩ := h.small.zero
  have u := (h.identify (h.small.inner (show ‖x‖ ≤ r/3 by linarith [h.pos]))).1
  exact ⟨x,b,by rw [← u,e,h.initial]⟩

public theorem slope (k : ‖z‖ ≤ r/4) (e : f z = 0) :
    0 < ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ 3/2*‖deriv g 0‖ := by
  have d : ‖z‖ ≤ r/3 := by linarith [h.pos]
  have b := h.small.inner d
  have a := h.hol _ Charts.center_mem
  have y : readout g f z = 0 := by
    have q := h.inj.leftInvOn_invFunOn Charts.center_mem
    rw [readout,comp_apply,e,show invFunOn g disk 0 = 0 by rwa [h.initial] at q]
  have u : g ∘ readout g f =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_ball.eventually_mem b] with w hw using (h.identify hw).1
  have t : AnalyticAt ℂ g (readout g f z) := by rwa [y]
  rw [← u.deriv_eq,deriv_comp _ t.differentiableAt (h.small.hol z b).differentiableAt,y,norm_mul]
  obtain ⟨j,l⟩ := h.small.slope d
  exact ⟨mul_pos (norm_pos_iff.mpr (h.inj.deriv_ne_zero isOpen_ball Charts.center_mem a))
    (by linarith),by rw [mul_comm]; exact mul_le_mul_of_nonneg_right l (norm_nonneg _)⟩

end Near

end
end MandelbrotArea.Rigidity.Moving
