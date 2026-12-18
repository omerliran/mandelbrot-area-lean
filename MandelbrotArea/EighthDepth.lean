module

public import MandelbrotArea.OriginCoverage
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
# The precritical phase estimate with the eighth power

Compare both chart derivatives at the same point. Near the edge,
the inclusion derivative controls their ratio. In the other case,
the orbit bound at the farthest filled point supplies the missing
two powers of the depth.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


open scoped ComplexConjugate

variable {c z x : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ}
    (h : Charts c n U V φ ψ)


include h

public lemma tail_base :
    deriv (tailChart c n U ψ) 0 = deriv φ 0 ^ 2 :=
  mul_left_cancel₀ h.nonzero (h.tail_deriv.trans h.derivative)

private lemma estimate (d : z ∈ disk) :
    phaseValue c n (tailChart c n U ψ z)*(1-‖z‖)^2 * ‖deriv φ 0‖^2 ≤
    16*‖deriv ψ z‖^2 := by
  have l : ‖z‖ < 1 := mem_ball_zero_iff.mp d
  obtain ⟨a,b⟩ := Univalent.reverse_growth h.tail_analytic h.tail_inj l
  rw [h.tail_zero] at a
  rw [tail_base h,norm_pow] at b
  have y := mul_le_mul a b (by positivity) (by positivity)
  rw [phaseValue,← ChartsAt.tangent h d]
  linarith [mul_le_mul_of_nonneg_left y (sq_nonneg ‖(orbit c (tailChart c n U ψ z) n).2‖)]

variable (s : U ⊆ V)
include s

private lemma outer (a : (1-‖inclusion φ ψ 0‖)^3 ≤ 16*‖deriv (inclusion φ ψ) 0‖) :
    phaseValue c n (tailChart c n U ψ (inclusion φ ψ 0))*(1-‖inclusion φ ψ 0‖)^8 ≤ 4096 := by
  have d := h.inclusion_maps s Charts.center_mem
  have l : ‖inclusion φ ψ 0‖ < 1 := mem_ball_zero_iff.mp d
  have v := sub_pos.mpr l
  have b : 0 < ‖deriv φ 0‖ :=
    norm_pos_iff.mpr (h.source.bij.injOn.deriv_ne_zero isOpen_ball Charts.center_mem
      (h.source.analytic _ Charts.center_mem))
  have t : ‖deriv ψ (inclusion φ ψ 0)‖ * (1-‖inclusion φ ψ 0‖)^3 ≤ 16*‖deriv φ 0‖ := by
    rw [h.inclusion_deriv s,norm_mul]
    linarith [mul_le_mul_of_nonneg_left a (norm_nonneg (deriv ψ (inclusion φ ψ 0)))]
  have w := mul_le_mul_of_nonneg_right (estimate h d) (pow_nonneg v.le 6)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos b)).mp
  linarith [pow_le_pow_left₀ (by positivity) t 2]

public theorem eighth (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) :
    phaseValue c n (tailChart c n U ψ (inclusion φ ψ 0))*(1-‖inclusion φ ψ 0‖)^8 ≤ 4096 := by
  obtain ⟨y,m,t,l⟩ := h.extreme p k
  rcases le_total (1+‖inclusion φ ψ 0‖) (2*‖y‖^2) with b|b
  · exact outer h s (h.edge s m t l b)
  have d := h.inclusion_maps s Charts.center_mem
  have e := ChartsAt.phase h d (h.inclusion_center s)
  obtain ⟨w,a,u,_,j⟩ := h.maximum p k
  have v := sub_pos.mpr (mem_ball_zero_iff.mp d)
  have f : (1-‖inclusion φ ψ 0‖)^2 ≤ 4*(1-‖w‖^2)^2 := by
    have h1 : 1-‖inclusion φ ψ 0‖ ≤ 2*(1-‖w‖^2) := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (l w a u) 2]
    linarith [pow_le_pow_left₀ v.le h1 2]
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg (1-‖inclusion φ ψ 0‖)),
    mul_le_mul_of_nonneg_left f (norm_nonneg (dyn c (n+1)))]

end
end MandelbrotArea.Rigidity.Moving
