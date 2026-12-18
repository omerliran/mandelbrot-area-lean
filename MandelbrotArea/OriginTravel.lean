module

public import MandelbrotArea.OriginChain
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
# A finite sum controls the total displacement

Only the moving origins are charged. When they vanish this argument
costs zero even if the entire orbit is long or very distorted.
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


public lemma positive (u : i ≤ n) : 0 < scale G i :=
  norm_pos_iff.mpr ((h.inj _ u).deriv_ne_zero isOpen_ball Charts.center_mem
    (h.hol _ u _ Charts.center_mem))

public lemma correction (p : 0 < r) (l : r ≤ 1/8) (b : i < n)
    (k : ‖w‖ ≤ 5*r/4) (m : ‖w‖+charge r a G s i ≤ 1/4) :
    ∃ x : ℂ, ‖x-w‖ ≤ charge r a G s i ∧
      G (i+1) x + s (i+1) = quad a (G i w+s i) := by
  let z := residual a G s i + 2*(G i w-G i 0)*s i
  have v := h.positive b
  have e : 4*‖z‖ ≤ charge r a G s i * ‖deriv (G (i+1)) 0‖ := by
    change _ ≤ charge r a G s i * scale G (i+1)
    rw [charge,div_mul_cancel₀ _ v.ne']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold scale
    linarith [size (h.hol i b.le) (h.inj i b.le) l k]
  obtain ⟨x,d,f⟩ := slide (h.hol (i+1) b) (h.inj _ b)
    (by unfold charge scale; positivity) m e
  refine ⟨x,d,?_⟩
  have y : w ∈ disk := mem_ball_zero_iff.mpr (by linarith)
  rw [f,h.step _ b _ y]
  unfold z residual
  rw [h.step _ b _ Charts.center_mem]
  unfold quad
  ring

public theorem travel (p : 0 < r) (l : r ≤ 1/8)
    (t : spent r a G s n ≤ r/4) (b : ‖z‖ < r) (u : i ≤ n) :
    ∃ x : ℂ, ‖x-z‖ ≤ spent r a G s i ∧
      G i x + s i = (quad a)^[i] (G 0 z+s 0) := by
  induction i with
  | zero => exact ⟨z,by simp [spent],rfl⟩
  | succ i ih =>
    obtain ⟨w,k,j⟩ := ih (Nat.le_of_succ_le u)
    have y : ‖w‖ ≤ ‖z‖ + spent r a G s i := by linarith [norm_sub_norm_le w z]
    have q : ‖w‖ ≤ 5*r/4 := by
      linarith [spent_mono p a G s (Nat.le_of_succ_le u)]
    have A : spent r a G s (i+1) = spent r a G s i + charge r a G s i :=
      Finset.sum_range_succ _ _
    have m : ‖w‖ + charge r a G s i ≤ 1/4 := by
      linarith [spent_mono p a G s u]
    obtain ⟨x,e,f⟩ := h.correction p l u q m
    refine ⟨x,?_,?_⟩
    · rw [A,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub x w z).trans (add_le_add e k)
    · rw [iterate_succ_apply',f,j]

public theorem endpoint (p : 0 < r) (l : r ≤ 1/8)
    (t : spent r a G s n ≤ r/4) (b : ‖z‖ < r) (e : s n = 0) :
    ∃ x ∈ disk, ‖z-x‖ ≤ r/4 ∧ G n x = (quad a)^[n] (G 0 z+s 0) := by
  obtain ⟨x,d,f⟩ := h.travel p l t b le_rfl
  rw [e,add_zero] at f
  exact ⟨x,mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le x z]),
    by rw [norm_sub_rev]; exact d.trans t,f⟩

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
