module

public import MandelbrotArea.RescalePrefix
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
# The largest slope, reduced to a separated transition and two time inequalities
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- A terminal transition with explicit inequalities on the indices. -/
public structure Timed (c w : ℂ) (n : ℕ) (B : ℝ) (i j : ℕ) : Prop extends
    Terminal c w n B i j where
  prior : gap i j < i
  residual : n ≤ j+1+gap i j

namespace Window
variable (h : Window c n w v L R ε)
include h

public theorem finish_at (s : NoShort c n) (b : 144 ≤ B) (a : 192*ε ≤ 1)
    (m : 6*Real.log B + 36*π < R)
    (o : ∀ x ∈ zeros c n, dist w c ≤ K*dist x c)
    (f : 2*K+1 ≤ B^2) : ∃ i j, slope L j = 1 ∧ Timed c w n B i j := by
  have b' : 1 ≤ B := by linarith only [b]
  have g := Real.log_nonneg b'
  obtain ⟨j,l,p⟩ := h.peak
  have k : 12*π < R := by linarith only [Real.pi_pos,m,g]
  obtain ⟨i,t,v⟩ := h.previous l (by linarith only [a,p,h.error]) (by rwa [p,mul_one])
  have r : 64*ε ≤ slope L i := by linarith only [a,p,v]
  have y : R ≤ 3*(R*slope L i) := by
    rw [p] at v
    linarith only [mul_le_mul_of_nonneg_left v h.radius.le]
  have e : 2*(Real.log B + π) < R*slope L i := by
    linarith only [y,m,Real.pi_pos]
  have z := h.large_jump b s l t r e
  have u : 64*ε ≤ 1 := by linarith only [a,h.error]
  have d : 4*π < R := by linarith only [k,Real.pi_pos]
  have S : Terminal c w n B i j := by
    refine ⟨z,?_,?_⟩
    · intro q w' x' y y'
      exact h.later_free l p u b' d r e t.lt x' w' y'
    intro q m' y y'
    exact h.end_free l p u b' d (by linarith only [m,Real.pi_pos,g]) m' y'
  refine ⟨i,j,p,S,?_,S.no_later b⟩
  exact h.before z (by linarith only [r,h.error]) (by
    linarith only [m,y,g,Real.pi_pos]) o f

public theorem finish (s : NoShort c n) (b : 144 ≤ B) (a : 192*ε ≤ 1)
    (m : 6*Real.log B + 36*π < R)
    (o : ∀ x ∈ zeros c n, dist w c ≤ K*dist x c)
    (f : 2*K+1 ≤ B^2) : ∃ i j, Timed c w n B i j := by
  obtain ⟨i,j,_,u⟩ := h.finish_at s b a m o f
  exact ⟨i,j,u⟩

end Window

@[expose] public def width (B : ℝ) : ℝ := 6*Real.log B + 36*π + 1

public lemma width_large (b : 144 ≤ B) : 1 ≤ width B := by
  unfold width
  linarith only [Real.pi_pos,Real.log_nonneg (by linarith only [b] : 1 ≤ B)]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
