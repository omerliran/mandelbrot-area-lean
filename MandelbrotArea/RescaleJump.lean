module

public import MandelbrotArea.RescaleBound
public import MandelbrotArea.RescalePeak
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
# Transition constraints on critical returns and intermediate annuli
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

@[expose] public def gap (i j : ℕ) := j-(i+1)

@[expose] public def sqsize (c w : ℂ) (i : ℕ) : ℝ := ‖(quad c)^[i] w‖^2

/-- Conditions involving actual iterates at one common base point.
The integer i is the earlier time, and the gap from i to j is q+1. -/
public structure Jump (c w : ℂ) (n : ℕ) (B : ℝ) (i j : ℕ) : Prop where
  lt : i < j
  stop : j < n
  scale : Branch c n (gap i j) B (sqsize c w i)
  growth : B*sqsize c w i < 144*sqsize c w j
  ret : B*‖critical (gap i j) c‖ ≤ 6*‖(quad c)^[j] w‖
  omits : ∀ p, i+1+p < n → ∀ z, sqsize c w i ≤ B*dist z c → dist z c ≤ B*sqsize c w i →
    (quad c)^[p] z ≠ 0

public lemma Jump.increase (v : Jump c w n B i j) (b : 144 ≤ B) :
    sqsize c w i < sqsize c w j := by
  linarith only [v.growth,mul_le_mul_of_nonneg_right b v.scale.positive.le]

public lemma Jump.ordered (v : Jump c w n B i j) (u : Jump c w n B j k) (b : 144 ≤ B) :
    gap j k ≤ gap i j := v.scale.ordered u.scale (v.increase b).le

/-- If the next time difference is strictly shorter, the original
orbit must also jump across a band of radii. -/
public lemma Jump.skip (v : Jump c w n B i j) (u : Jump c w n B j k)
    (s : NoShort c n) (l : gap j k < gap i j) :
    B^3*sqsize c w i ≤ 4608*sqsize c w k := by
  have a := v.scale.earlier s l
  have b : 0 ≤ B := by linarith only [v.scale.large]
  have p := pow_le_pow_left₀ (by positivity) u.ret 2
  unfold sqsize
  unfold sqsize at a
  linarith only [p,mul_le_mul_of_nonneg_right a (sq_nonneg B)]

namespace Window
variable (h : Window c n w v L R ε)
include h

public theorem jump (b : 144 ≤ B) (f : 16*ε*R ≤ 1) (s : NoShort c n)
    (l : j < n) (q : Step L ε i j) (e : 3*ε ≤ slope L i)
    (k : 2*(Real.log B + π) < R*slope L i) : Jump c w n B i j := by
  have u : i+1 ≤ j := q.lt
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u
  have d := h.branch q l (by linarith only [b] : 32 ≤ B) e k f
  have g : gap i (i+1+m) = m := by unfold gap; omega
  refine ⟨q.lt,l,?_,h.grows q l d e s,?_,?_⟩
  · rw [g]; exact d
  · rw [g]; exact h.return_bound q l d e
  exact fun p m z t r ↦ h.annulus_free (q.lt.trans l) (by linarith only [b] : 1 ≤ B)
    (by linarith only [e,h.error]) k t r m

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
