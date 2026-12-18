module

public import MandelbrotArea.RescaleLast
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
# A second univalent return at the terminal end of the orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Window
variable (h : Window c n w v L R ε)
include h

public theorem tail_disk (l : j < n) (p : slope L j = 1) (e : 64*ε ≤ 1)
    (b : 1 ≤ B) (a : 4*π < R) (k : 2*(Real.log B + π) < R) (u : j+1+q ≤ n) :
    InjOn ((quad c)^[q]) (ball c (B*sqsize c w j)) := by
  refine inject_of_side fun m t x r y s f ↦ ?_
  have g : j+1+m < n := by omega
  have e' : 64*ε ≤ slope L j := by rwa [p]
  have z := (h.doubling (by omega : j < j+1+m) g (by linarith only [e',h.error])
    (by rwa [p,mul_one])).resolve_right (by
      intro v
      linarith only [p,e,h.small _ g,v])
  obtain ⟨U,v,F⟩ := h.cap l g b e' (by rwa [p,mul_one]) z
  have d := F _ (ball_subset_closedBall r)
  have g' := F _ (ball_subset_closedBall s)
  rw [f,neg_sub_left,norm_neg,add_comm U] at d
  have w := norm_sub_le ((quad c)^[m] y + U) ((quad c)^[m] y - U)
  rw [show ∀ a b : ℂ, a+b-(a-b) = 2*b from fun a b ↦ by ring,
    norm_mul,Complex.norm_two] at w
  linarith only [d,g',w,norm_pos_iff.mpr v]

public theorem tail_branch (z : (quad c)^[n] w = 0)
    (l : j < n) (p : slope L j = 1) (e : 64*ε ≤ 1)
    (b : 32 ≤ B) (a : 4*π < R) (k : 2*(Real.log (2*B^2) + π) < R) (u : j+1+q = n) :
    Branch c n q B (2*B*sqsize c w j) := by
  have o : 0 < sqsize c w j := sq_pos_of_pos (norm_pos_iff.mpr (h.free _ l))
  have P : 0 < B := by linarith only [b]
  refine ⟨by positivity,b,by omega,?_,(quad c)^[j+1] w,?_,?_⟩
  · rw [show B*(2*B*sqsize c w j) = 2*B^2*sqsize c w j by ring]
    exact h.tail_disk l p e (by nlinarith only [b]) a k u.le
  · rw [← iterate_add_apply,Nat.add_comm,u,z]
  rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  change B * sqsize c w j < _
  linarith only [mul_pos P o]

end Window

namespace Window
variable (h : Window c n w v L R ε)
include h

/-- On a window based at a true terminal root the phase at a
maximal slope has arbitrarily small modulus as the radius grows. -/
public theorem peak_size (s : c ∈ exceptional) (z : (quad c)^[n] w = 0)
    (l : j < n) (p : slope L j = 1) (e : 2*ε ≤ 1)
    (b : 1 ≤ B) (k : 10^9*Real.log B < R) : B*‖(quad c)^[j] w‖ ≤ 10000 := by
  have t := Real.log_nonneg b
  obtain ⟨x,m,u⟩ := h.lift (t:=(Real.log B:ℂ)) l (by rwa [p]) (by
    rw [p,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t]
    linarith only [t,k])
  have d := (abs_le.mp (h.proximity l m)).1
  rw [u,p,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t] at d
  have a : ‖x‖ ≤ 2*Real.log B := by
    linarith only [d,mul_le_mul_of_nonneg_right e (norm_nonneg x)]
  have V := norm_pos_iff.mpr h.scale
  have free (i) (g : i < n) (y) (t : y ∈ ball w (‖v‖*R)) : (quad c)^[i] y ≠ 0 :=
    fun o ↦ (mem_ball.mp t).not_ge (h.absent o g)
  have X : w+v*x ∈ ball w (Rigidity.safe (‖v‖*R)) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Rigidity.safe]
    linarith only [mul_lt_mul_of_pos_left k V,mul_le_mul_of_nonneg_left a V.le,mul_nonneg V.le t]
  have h' := h.radius
  have q := displaced s z (by positivity) free X l
  rw [h.repr j l x m,u,norm_mul,Complex.norm_exp,Complex.ofReal_re,
    Real.exp_log (one_pos.trans_le b),mul_comm] at q
  exact q

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
