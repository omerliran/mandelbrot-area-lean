module

public import MandelbrotArea.RescaleQuiet
public import MandelbrotArea.BackwardAccount
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The first obstruction to a terminal pullback
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- A pullback meeting the critical value must cross the boundary of
every central disk that separates its marked point from the center. -/
public lemma crossing (h : Pullback c z m r g) (a : c ∈ g '' disk) (p : 0 < R)
    (u : InjOn ((quad c)^[m]) (ball c (2*R))) (e : R ≤ dist (g 0) c) :
    dist (critical m c) z < r ∧ R*‖dyn c m‖ < 8*r := by
  have f (v) (t : v ∈ disk) : dist ((quad c)^[m] (g v)) z < r := by
    rw [h.solves v t,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg h.pos.le]
    exact mul_lt_of_lt_one_right h.pos (mem_ball_zero_iff.mp t)
  obtain ⟨v,t,y⟩ := a
  have d := f v t
  rw [y,← critical_eq] at d
  refine ⟨d,?_⟩
  obtain ⟨w,b,w'⟩ := (convex_ball (0:ℂ) 1).isPreconnected.intermediate_value
    (f:=fun a ↦ dist (g a) c) t Charts.center_mem
    (by simp only [dist_eq_norm]; exact (h.ana.continuousOn.sub continuousOn_const).norm)
    (show R ∈ Icc (dist (g v) c) (dist (g 0) c) by rw [y,dist_self]; exact ⟨p.le,e⟩)
  change dist (g w) c = R at w'
  have k : R*‖deriv ((quad c)^[m]) c‖/4 ≤
      dist ((quad c)^[m] (g w)) ((quad c)^[m] c) := by
    by_contra! j
    have l : R < 2*R := by linarith only [p]
    obtain ⟨x,i,x'⟩ := koebe_quarter' ((iterate_entire c m).mono (subset_univ _))
      (u.mono (ball_subset_ball l.le)) (mem_ball.mpr j)
    have q := u (ball_subset_ball l.le i) (mem_ball.mpr (w'.trans_lt l)) x'
    exact (mem_ball.mp i).ne (q ▸ w')
  rw [(state c c m).2.deriv,← critical_eq] at k
  change R*‖dyn c m‖/4 ≤ _ at k
  linarith only [d,k,f w b,dist_triangle_right ((quad c)^[m] (g w)) (critical m c) z]

/-- Pull back until the critical value enters the inverse image. -/
public lemma first_block (p : 0 < r) (e : l ≤ n)
    (a : 4*dist (critical (n-l) c) c*‖deriv ((quad c)^[l]) (critical (n-l) c)‖ < r) :
    ∃ m ≤ l, ∃ g, Pullback c (critical n c) m r g ∧ g 0 = critical (n-m) c ∧
      c ∈ g '' disk := by
  by_contra! v
  have h : ∀ m ≤ l, Backward.Inverse c (critical n c) (critical (n-m) c) m r := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact land p rfl (fun _ t ↦ by omega)
    | succ m ih =>
      intro t
      obtain ⟨g,u,b⟩ := ih (by omega)
      apply Backward.advance u _ (v m (by omega) g u b)
      rw [b,show n-m=n-(m+1)+1 by omega]
      rfl
  obtain ⟨g,u,b⟩ := h l le_rfl
  have k : ‖deriv g 0‖ ≤ 4*dist (critical (n-l) c) c := by
    by_contra! y
    apply v l le_rfl g u b
    apply koebe_quarter u.ana u.inj
    rw [mem_ball,b,dist_comm]
    linarith only [y]
  have d := u.slope Charts.center_mem
  rw [b] at d
  rw [(state c _ l).2.deriv] at a
  change 4*dist (critical (n-l) c) c*‖mulAt c (critical (n-l) c) l‖ < r at a
  linarith only [d,a,mul_le_mul_of_nonneg_right k (norm_nonneg (mulAt c (critical (n-l) c) l))]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
