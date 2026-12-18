module

public import MandelbrotArea.RescaleRate
public import MandelbrotArea.RescaleBridge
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
# A preimage deep inside each intermediate return disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- A return to a small central subdisk together with a large univalent
disk at the critical value and no earlier zeros in the intervening
annulus. The integer q counts steps from c rather than from 0. -/
public structure Branch (c : ℂ) (n q : ℕ) (B d : ℝ) : Prop where
  positive : 0 < d
  large : 32 ≤ B
  short : q < n
  univalent : InjOn ((quad c)^[q]) (ball c (B*d))
  zero : ∃ y, (quad c)^[q] y = 0 ∧ B*dist y c < d

namespace Window
variable (h : Window c n w v L R ε)
include h

/-- A significant transition produces an actual preimage inside
the hole of the omitted annulus. -/
public theorem branch_of_univalent (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (b : 32 ≤ B) (e : 3*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    (s : InjOn ((quad c)^[q]) (ball c (B*‖(quad c)^[i] w‖^2))) : Branch c n q B (‖(quad c)^[i] w‖^2) := by
  have z := norm_pos_iff.mpr (h.free i (a.lt.trans l))
  refine ⟨by positivity,b,by omega,s,?_⟩
  let x := (quad c)^[i+1] w
  have m : dist x c = ‖(quad c)^[i] w‖^2 := by
    rw [dist_eq_norm]; unfold x
    rw [iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  have v : ball x (16*‖(quad c)^[i] w‖^2) ⊆ ball c (B*‖(quad c)^[i] w‖^2) :=
    ball_subset_ball' (by
      have z' := sq_pos_of_pos z
      linarith only [m,mul_le_mul_of_nonneg_right b z'.le,z'])
  have r : ‖(quad c)^[q] x‖ ≤ 2*‖(quad c)^[i] w‖^2*‖deriv ((quad c)^[q]) x‖ := by
    have g := h.lower a l e
    rw [Nat.add_comm (i+1) q,iterate_add_apply] at g
    exact g
  have g : (quad c)^[q] x ≠ 0 := by
    unfold x
    rw [← iterate_add_apply,Nat.add_comm]
    exact h.free _ l
  have u : (0:ℂ) ∈ ball ((quad c)^[q] x)
      ((16*‖(quad c)^[i] w‖^2) * ‖deriv ((quad c)^[q]) x‖ / 4) := by
    rw [mem_ball,dist_zero_left]
    linarith only [r,norm_pos_iff.mpr g]
  obtain ⟨y,t,y0⟩ := koebe_quarter' ((iterate_entire c q).mono (subset_univ _)) (s.mono v) u
  refine ⟨y,y0,lt_of_not_ge fun p ↦ ?_⟩
  exact h.annulus_free (a.lt.trans l) (by linarith only [b] : 1 ≤ B)
    (by linarith only [e,h.error]) k p (mem_ball.mp (v t)).le l y0

public theorem branch (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (b : 32 ≤ B) (e : 3*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    (f : 16*ε*R ≤ 1) : Branch c n q B (‖(quad c)^[i] w‖^2) := by
  exact h.branch_of_univalent a l b e k
    (h.univalent a l (by linarith only [b]) (by linarith only [e,h.error]) k f)

end Window

public theorem Branch.distance (b : Branch c n q B d) (h : Nearest c n r) :
    B*r < d := by
  obtain ⟨x,u,l⟩ := b.zero
  exact (mul_le_mul_of_nonneg_left (h.minimum x ⟨q,b.short,u⟩)
    (by linarith only [b.large] : 0 ≤ B)).trans_lt l

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
