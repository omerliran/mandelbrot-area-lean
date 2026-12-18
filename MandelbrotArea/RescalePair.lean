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
# A pair of roots gives a large window at logarithmic cost
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity Schottky
@[expose] public def separation (B : ℝ) : ℝ := 10^8*16*576*width B

public lemma separation_large (b : 144 ≤ B) : 1 ≤ separation B := by
  unfold separation
  linarith only [width_large b]

public theorem pair (s : c ∈ exceptional) (p : 0 < d) (e : 1 ≤ A)
    (u : ∀ y ∈ zeros c n, d ≤ dist y c)
    (z : (quad c)^[n] x = 0) (l : dist x c ≤ K*d)
    (f : ∀ y, Earlier c n y → dist c y ≤ A * dist x y)
    (g : (quad c)^[n] y = 0) (j : y ≠ x)
    (a : 1 ≤ K) (b : 144 ≤ B)
    (v : separation B*A*dist y x < d) :
    ∃ w v L, Window c n w v L (width B) (1/192) ∧
      (∀ y ∈ zeros c n, dist w c ≤ (K+1) * dist y c) ∧
      ∀ i < n, ‖(quad c)^[i] w‖ ≤ 10000 := by
  have t := one_pos.trans_le e
  have m : 0 < d/A := by positivity
  have w : ∀ i < n, ∀ z ∈ ball x (d/A), (quad c)^[i] z ≠ 0 := by
    intro i h z q r
    have o := u z ⟨i,h.le,r⟩
    rw [dist_comm] at o
    have h' := o.trans (f _ ⟨i,h,r⟩)
    rw [dist_comm x] at h'
    exact (mem_ball.mp q).not_ge ((div_le_iff₀' t).mpr h')
  have h := width_large b
  have q : 0 < 16*(576*width B) := by positivity
  have x' : ¬ InjOn ((quad c)^[n]) (ball x (safe (d/A)/(16*(576*width B)))) := by
    intro r
    have o : y ∈ ball x (safe (d/A)/(16*(576*width B))) := by
      rw [mem_ball,lt_div_iff₀ q,safe,lt_div_iff₀ (by norm_num),lt_div_iff₀ t]
      unfold separation at v
      linarith only [v]
    exact j (r o (mem_ball_self (div_pos (safe_pos m) q)) (g.trans z.symm))
  obtain ⟨w',m',v',L',Z⟩ := window_on (safe_pos m)
    (by linarith only [h] : 1 ≤ 576*width B) (zero_lt_one.trans_le h) (by linarith only [h])
    (show (0:ℝ)<1/192 by norm_num) (by linarith) (fun i h z a ↦
      w i h z (safe_sub m a)) x'
  have j' := ball_subset_ball (half_lt_self (safe_pos m)).le m'
  refine ⟨w',v',L',Z,?_,fun _ i ↦ displaced s z m w j' i⟩
  intro z o
  have b' := (mem_ball.mp (safe_sub m j')).le.trans (div_le_self p.le e)
  have J := mul_le_mul_of_nonneg_left (u _ o) (zero_le_one.trans a)
  linarith only [dist_triangle w' x c,b',l,u _ o,J]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
