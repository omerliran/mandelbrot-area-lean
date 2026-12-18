module

public import MandelbrotArea.KoebeGrowth
public import MandelbrotArea.SingleReturn
public import MandelbrotArea.LittleFilled
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The critical derivative and conformal radii

A quadratic-like restriction supplied with disk charts forces
ψ'(0) = Dₙ φ'(0)². This identity holds before imposing any bound
on the positions of the little filled sets.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma return_derivatives (c : ℂ) (n : ℕ) :
    deriv ((quad c)^[n+1]) 0 = 0 ∧ deriv (deriv ((quad c)^[n+1])) 0 = 2*dyn c n := by
  have b : AnalyticAt ℂ (quad c) 0 := by unfold quad; fun_prop
  have h := iterate_entire c n (quad c 0) (mem_univ _)
  have d : deriv (quad c) = fun z ↦ 2*z := funext fun z ↦ (quad_deriv c z).deriv
  have u : quad c 0 = c := by simp [quad]
  rw [iterate_succ,deriv_comp _ h.differentiableAt b.differentiableAt,
    Univalent.second_comp h b,d,u,(state c c n).2.deriv,
    ((hasDerivAt_id' (0:ℂ)).const_mul 2).deriv]
  simp [dyn,mul_comm]

public structure Charts (c : ℂ) (n : ℕ) (U V : Set ℂ) (φ ψ : ℂ → ℂ) : Prop where
  source : DiskMap φ U
  target : DiskMap ψ V
  center : φ 0 = 0
  equation : ∀ z ∈ disk, (quad c)^[n+1] (φ z) = ψ (z^2)

public lemma QuadraticLike.charts {c : ℂ} {n : ℕ} {U V : Set ℂ}
    (h : QuadraticLike ((quad c)^[n+1]) U V) :
    ∃ φ ψ, Charts c n U V φ ψ := by
  obtain ⟨φ,ψ,a,b,k,e⟩ := h.degree_two
  exact ⟨φ,ψ,a,b,k,e⟩

namespace Charts

variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)

public lemma center_mem : (0:ℂ) ∈ disk := mem_ball_self one_pos

include h

public lemma value : ψ 0 = critical n c := by
  simpa only [h.center,zero_start,zero_pow (show 2 ≠ 0 by decide)] using
    (h.equation 0 center_mem).symm

public theorem derivative : deriv ψ 0 = dyn c n * deriv φ 0 ^ 2 := by
  let sq := fun z : ℂ ↦ z^2
  have a := h.source.analytic 0 center_mem
  have b : AnalyticAt ℂ ψ (sq 0) := by simpa [sq] using h.target.analytic 0 center_mem
  have d : AnalyticAt ℂ sq 0 := by unfold sq; fun_prop
  have e : ((quad c)^[n+1] ∘ φ) =ᶠ[𝓝 0] (ψ ∘ sq) := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw
    exact h.equation _ hw
  have j : deriv sq = fun z ↦ 2*z := by
    funext z
    simp [sq]
  have t := e.deriv.deriv_eq
  obtain ⟨f,g⟩ := return_derivatives c n
  rw [Univalent.second_comp (iterate_entire c (n+1) (φ 0) (mem_univ _)) a,
    Univalent.second_comp b d,h.center,f,g,j,
    ((hasDerivAt_id' (0:ℂ)).const_mul 2).deriv,show sq 0 = 0 by simp [sq]] at t
  linear_combination -t/2

public lemma nonzero : dyn c n ≠ 0 := by
  have t := h.target.bij.injOn.deriv_ne_zero (show IsOpen disk from isOpen_ball)
    center_mem (h.target.analytic _ center_mem)
  rw [h.derivative] at t
  exact left_ne_zero_of_mul t

end Charts

end
end MandelbrotArea.Periods.Renorm
