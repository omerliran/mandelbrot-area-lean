module

public import MandelbrotArea.RescaleRimDisk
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
# Univalent branches with separation exponential in the logarithmic derivative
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

public lemma no_hit (l : i < n) (g : i+1+q < n) (b : 1 ≤ B)
    (e : 64*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    (a : slope L (i+1+q) ≤ ε) (y0 : (quad c)^[q] y = 0) :
    B*sqsize c w i < dist y c := by
  by_contra! s
  obtain ⟨u,v,f⟩ := h.cap l g b e k a
  have d := f y (mem_closedBall.mpr s)
  rw [y0,zero_sub,norm_neg] at d
  linarith only [d,norm_pos_iff.mpr v]

public theorem large_disk (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (b : 1 ≤ B) (e : 64*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i) :
    InjOn ((quad c)^[q]) (ball c (B*sqsize c w i)) := by
  refine inject_of_side fun m u x r y s t ↦ ?_
  have g := Nat.add_lt_add_left u (i+1)
  obtain ⟨U,z,F⟩ := h.cap (a.lt.trans l) (g.trans l) b e k
    (a.between _ (by omega) g)
  have d := F _ (ball_subset_closedBall r)
  have v := F _ (ball_subset_closedBall s)
  rw [t,neg_sub_left,norm_neg,add_comm U] at d
  have p := norm_sub_le ((quad c)^[m] y + U) ((quad c)^[m] y - U)
  rw [show ∀ a b : ℂ, a+b-(a-b) = 2*b from fun a b ↦ by ring,
    norm_mul,Complex.norm_two] at p
  linarith only [d,v,p,norm_pos_iff.mpr z]

public theorem large_branch (a : Step L ε i (i+1+q)) (l : i+1+q < n)
    (b : 32 ≤ B) (e : 64*ε ≤ slope L i) (k : 2*(Real.log B + π) < R*slope L i)
    : Branch c n q B (‖(quad c)^[i] w‖^2) := by
  exact h.branch_of_univalent a l b (by linarith only [e,h.error]) k
    (h.large_disk a l (by linarith only [b]) e k)

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
