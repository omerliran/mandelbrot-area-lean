module

public import MandelbrotArea.OriginPassage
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
# The score of the attracting component

Only the ratios of the initial and final chart scales enter.
No factor depends on the number of iterates.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i : ℕ} {r : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}

public theorem edge {f : ℂ → ℂ} (b : AnalyticOnNhd ℂ f disk) (l : InjOn f disk)
    (hr : r ≤ 1/8) (d : ‖w‖ ≤ r/4) :
    3/4*‖deriv f 0‖ ≤ ‖deriv f w‖ ∧ ‖f w-f 0‖ ≤ r*‖deriv f 0‖ := by
  have t : ‖w‖ ≤ 1/32 := by linarith
  have e : ‖w‖ < 1 := by linarith
  constructor
  · have u := (Univalent.recentered b l e).2
    have v : (1+‖w‖)^3 ≤ (33/32:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith [norm_nonneg (deriv f w),
      mul_le_mul_of_nonneg_left v (norm_nonneg (deriv f w)),
      mul_le_mul_of_nonneg_right t (norm_nonneg (deriv f 0))]
  · have h := size b l (show r/2 ≤ 1/8 by linarith) (show ‖w‖ ≤ 5*(r/2)/4 by
      linarith [norm_nonneg w])
    linarith

@[expose] public def excursion (c : ℂ) (p : ℂ → ℂ) (r : ℝ) :=
  ‖c-p 0‖ / ‖deriv p 0‖ + r

@[expose] public def comparison (c : ℂ) (n : ℕ) (G : ℕ → ℂ → ℂ) (p : ℂ → ℂ) (r : ℝ) :=
  excursion c p r * scale G n ^ 2 / scale G 0

namespace Passage

variable (h : Passage c n G r p)
include h

public lemma jac (u : ‖w‖ ≤ r/4) (e : critical n (p w) = 0) :
    dist c (p w) * ‖centerDerivative (p w) n‖ ≤ 8 * comparison c n G p r := by
  have d := h.positive (Nat.zero_le _)
  have v := norm_pos_iff.mpr (h.univ.deriv_ne_zero isOpen_ball Charts.center_mem
    (h.ana _ Charts.center_mem))
  obtain ⟨_,l,k⟩ := h.slopes u e
  obtain ⟨b,g⟩ := edge h.ana h.univ h.rad u
  have t : dist c (p w) ≤ excursion c p r * ‖deriv p 0‖ := by
    rw [dist_eq_norm,excursion,add_mul,div_mul_cancel₀ _ v.ne']
    rw [norm_sub_rev] at g
    exact (norm_sub_le_norm_sub_add_norm_sub c (p 0) (p w)).trans (add_le_add le_rfl g)
  have m : ‖dyn (p w) n‖ * scale G 0 ≤ 2*scale G n := by
    have j := (edge (h.hol 0 (Nat.zero_le _)) (h.inj 0 (Nat.zero_le _)) h.rad u).1
    change 3/4*scale G 0 ≤ _ at j
    linarith [mul_le_mul_of_nonneg_left j (norm_nonneg (dyn (p w) n))]
  have y : ‖deriv (critical n) (p w)‖ * ‖deriv p 0‖ ≤ 2*scale G n := by
    linarith [mul_le_mul_of_nonneg_left b (norm_nonneg (deriv (critical n) (p w)))]
  have o := h.pos
  have j : 0 ≤ excursion c p r := by unfold excursion; positivity
  have q := mul_le_mul t (mul_le_mul m y (by positivity) (by unfold scale; positivity))
    (by positivity) (by positivity)
  rw [centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,comparison,
    ← mul_div_assoc,le_div_iff₀ d]
  apply (mul_le_mul_iff_left₀ v).mp
  linarith

public theorem center : ∃ C : ↑components, Periods.period C = n+1 ∧
    score c C ≤ (8*comparison c n G p r)^2 := by
  obtain ⟨w,l,e⟩ := h.orbit_end.zero
  change critical n (p w) = 0 at e
  obtain ⟨C,t,f,k⟩ := Schottky.root_index e (fun i hi j ↦ (h.slopes l e).1
    (precritical_zero hi ((critical_eq i _).symm.trans j)))
  refine ⟨C,t,?_⟩
  rw [score,f,k]
  exact pow_le_pow_left₀ (by positivity) (h.jac l e) _

end Passage

end
end MandelbrotArea.Rigidity.Moving
