module

public import MandelbrotArea.RescaleAnnulus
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Univalent return between consecutive large logarithmic slopes
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Window
variable (h : Window c n w v L R ε)
include h

public lemma crossing (a : Step L ε i j) (l : j < n)
    (b : 1 ≤ B) (e : 2*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    (f : 16*ε*R ≤ 1) (g : i+1+q < j) (p : y ∈ sphere c (B*‖(quad c)^[i] w‖^2)) :
    ‖(quad c)^[q] y - (quad c)^[i+1+q] w‖ ≤ ‖(quad c)^[i+1+q] w‖/4 := by
  have r := mem_sphere.mp p
  obtain ⟨z,m,u⟩ := h.annulus (a.lt.trans l) b e k (y:=y) (by
    rw [r]; exact (le_mul_of_one_le_left (sq_nonneg _) b).trans
      (le_mul_of_one_le_left (by have := zero_lt_one.trans_le b; positivity) b)) r.le
  have v : ‖L (i+1+q) z‖ ≤ 1/8 := by
    have t := h.advance a l (show i < i+1+q by omega) g m
    linarith only [f,t,mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp m).le h.error.le]
  have t := (Complex.norm_exp_sub_one_le (v.trans (by norm_num))).trans
    (show 2*‖L (i+1+q) z‖ ≤ 1/4 by linarith)
  rw [← u,← iterate_add_apply,Nat.add_comm q,h.repr _ (g.trans l) z m,
    ← mul_sub_one,norm_mul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left t (norm_nonneg _)

public lemma through (a : Step L ε i j) (l : j < n)
    (b : 1 ≤ B) (e : 2*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    (f : 16*ε*R ≤ 1) (g : i+1+q < j) (p : y ∈ ball c (B*‖(quad c)^[i] w‖^2)) :
    ‖(quad c)^[q] y - (quad c)^[i+1+q] w‖ ≤ ‖(quad c)^[i+1+q] w‖/4 := by
  have v : 0 < B*‖(quad c)^[i] w‖^2 := by
    have := zero_lt_one.trans_le b
    have := norm_pos_iff.mpr (h.free i (a.lt.trans l))
    positivity
  let H := fun y ↦ (quad c)^[q] y - (quad c)^[i+1+q] w
  have d : Differentiable ℂ H := fun x ↦
    (iterate_entire c q x (mem_univ x)).differentiableAt.sub_const _
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball d.diffContOnCl
    ?_ (subset_closure p)
  rw [frontier_ball _ v.ne']
  exact fun _ t ↦ h.crossing a l b e k f g t

/-- Between consecutive significant slopes, the iterate starting
at the critical value is univalent on a full large disk. -/
public theorem univalent (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (b : 1 ≤ B) (e : 2*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    (f : 16*ε*R ≤ 1) :
    InjOn ((quad c)^[q]) (ball c (B*‖(quad c)^[i] w‖^2)) := by
  refine inject_of_side fun m u x r y s t ↦ ?_
  have g := Nat.add_lt_add_left u (i+1)
  have d := h.through a l b e k f g r
  have v := h.through a l b e k f g s
  rw [t,neg_sub_left,norm_neg,add_comm ((quad c)^[i+1+m] w)] at d
  have p := norm_sub_le ((quad c)^[m] y + (quad c)^[i+1+m] w)
    ((quad c)^[m] y - (quad c)^[i+1+m] w)
  rw [show ∀ a b : ℂ, a+b-(a-b) = 2*b from fun a b ↦ by ring,
    norm_mul,Complex.norm_two] at p
  linarith only [d,v,p,norm_pos_iff.mpr (h.free _ (g.trans l))]

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
