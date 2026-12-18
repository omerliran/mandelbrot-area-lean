module

public import MandelbrotArea.OriginScore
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
# Values and scales at the moving origins

A disk at the last critical value supplies the whole string.
The input scale is the radius of that disk divided by the absolute
value of the dynamical derivative at the preimage.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


namespace StringOfDisks

variable {a c w z : ℂ} {n i : ℕ} {r : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}

variable (h : StringOfDisks c n G)
include h


public lemma identity (l : i ≤ n) {w : ℂ} (b : w ∈ disk) :
    G i w = (quad c)^[i] (G 0 w) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [h.step i l w b,ih (Nat.le_of_succ_le l),iterate_succ_apply']

public lemma state_eq (l : i ≤ n) : G i 0 = stateAt c (G 0 0) i :=
  h.identity l Charts.center_mem

public lemma scale_eq (l : i ≤ n) :
    scale G i = ‖derivative c (G 0 0) i‖ * scale G 0 := by
  have q : G i =ᶠ[𝓝 0] (quad c)^[i] ∘ G 0 := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with w hw using h.identity l hw
  rw [scale,scale,q.deriv_eq,deriv_comp _ (iterate_entire _ _ _ (mem_univ _)).differentiableAt
    (h.hol _ (Nat.zero_le _) _ Charts.center_mem).differentiableAt,(state _ _ _).2.deriv,
    norm_mul,derivative,gain_state]

public lemma landed : Lands c (G 0 0) n := by
  refine ⟨(h.identity le_rfl Charts.center_mem).symm.trans h.final,?_⟩
  intro j b e
  have v := h.positive le_rfl
  rw [h.scale_eq le_rfl,derivative,gain_state,precritical_zero b e,norm_zero,zero_mul] at v
  exact lt_irrefl _ v

omit h in
public theorem of_inverse {g : ℂ → ℂ} (b : CentralInverse c n r g) :
    ∃ G : ℕ → ℂ → ℂ, StringOfDisks c n G ∧ G 0 0 = g 0 ∧ scale G n = r := by
  let k := fun w : ℂ ↦ (r:ℂ)*w
  let J := g ∘ k
  have d := b.pos
  have e (w) (hw : w ∈ disk) : k w ∈ ball (0:ℂ) r := by
    unfold k
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d]
    exact mul_lt_of_lt_one_right d (mem_ball_zero_iff.mp hw)
  have u (w) (hw : w ∈ disk) : (quad c)^[n] (J w) = k w := b.inv _ (e w hw)
  let F (j : ℕ) := (quad c)^[j] ∘ J
  have z : F n =ᶠ[𝓝 0] k := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with w hw using u w hw
  refine ⟨F,⟨?_,?_,?_,(u 0 Charts.center_mem).trans (by simp [k])⟩,
    by simp [F,J,k],?_⟩
  · intro i _ w hw
    exact (iterate_entire _ _ _ (mem_univ _)).comp ((b.ana _ (e _ hw)).comp
      (analyticAt_const.mul analyticAt_id))
  · intro i hi x hx y hy j
    have l : k x = k y := by
      rw [← u x hx,← u y hy,show n=n-i+i by omega,iterate_add_apply,
        iterate_add_apply,show (quad c)^[i] (J x) = (quad c)^[i] (J y) from j]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr d.ne') l
  · exact fun i _ w _ ↦ iterate_succ_apply' _ _ _
  · rw [scale,z.deriv_eq,show deriv k 0 = (r:ℂ) by simp [k],
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos d]

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
