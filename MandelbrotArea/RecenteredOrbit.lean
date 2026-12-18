module

public import MandelbrotArea.EighthDepth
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
# Apply the translation test in the target coordinates

The automorphism placing the inverse image of zero at the
origin also takes it back to the original chart center. Growth
in the new coordinates controls the required radius.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


open scoped ComplexConjugate

variable {c z x : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ}
    (h : Charts c n U V φ ψ)


include h

public theorem recenter (b : z ∈ disk) (e : ψ z = 0) :
    ∃ G : ℕ → ℂ → ℂ, StringOfDisks c n G ∧
      G 0 0 = tailChart c n U ψ z ∧ G 0 z = c := by
  let G := fun i ↦ track c n U ψ i ∘ mobius z
  have u := mem_ball_zero_iff.mp b
  have m : AnalyticOnNhd ℂ (mobius z) disk :=
    fun w hw ↦ (contDiffAt_mobius (n := ⊤) u (mem_ball_zero_iff.mp hw)).analyticAt
  refine ⟨G,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i _ w hw
    exact (h.track_analytic i _ (mapsTo_mobius u hw)).comp (m _ hw)
  · exact fun i hi ↦ (h.track_inj hi).comp (injOn_mobius u) (mapsTo_mobius u)
  · exact fun i _ w _ ↦ iterate_succ_apply' _ _ _
  · unfold G
    rw [comp_apply,mobius_zero,track,comp_apply,h.tail_equation b,e]
  · unfold G
    rw [comp_apply,mobius_zero]
    rfl
  · unfold G
    rw [comp_apply,mobius_self,h.track_value]
    rfl

variable (s : U ⊆ V)
include s

@[expose] public def landing (c : ℂ) (n : ℕ) (U : Set ℂ) (φ ψ : ℂ → ℂ) :=
  tailChart c n U ψ (inclusion φ ψ 0)

public theorem returns :
    (quad c)^[n] (landing c n U φ ψ) = 0 :=
  (h.tail_equation (h.inclusion_maps s Charts.center_mem)).trans (h.inclusion_center s)

public theorem local_test (a : critical n c ≠ 0)
    {d : ℝ} (p : 0 < d) (l : d ≤ 1-‖inclusion φ ψ 0‖)
    (u : partialSum c (landing c n U φ ψ) n ≠ 0)
    (k : 64*sumCost c (landing c n U φ ψ) n (8/d^2) ≤ 1) :
    ∃ C : ↑components, Periods.period C = n+1 ∧
      score c C ≤ (12*phaseValue c n (landing c n U φ ψ))^2 := by
  have b := h.inclusion_maps s Charts.center_mem
  obtain ⟨G,t,y,f⟩ := recenter h b (h.inclusion_center s)
  change G 0 0 = landing c n U φ ψ at y
  have j : c ≠ G 0 0 := by
    intro j
    apply a
    exact (critical_eq n c).trans ((congrArg ((quad c)^[n]) (j.trans y)).trans (returns h s))
  rw [← y] at u k ⊢
  have z := mem_ball_zero_iff.mp b
  have v := Univalent.growth (t.hol 0 (Nat.zero_le _)) (t.inj 0 (Nat.zero_le _)) z
  rw [f,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr z))] at v
  have g := norm_nonneg (inclusion φ ψ 0)
  refine by_string t j u ?_ ?_ k
  · rw [le_div_iff₀ (by positivity)]
    linarith [pow_le_one₀ p.le (show d ≤ 1 by linarith) (n:=2)]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),scale]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le l 2)
      (norm_nonneg (c-G 0 0)),mul_le_of_le_one_right (norm_nonneg (deriv (G 0) 0)) z.le]

end
end MandelbrotArea.Rigidity.Moving
