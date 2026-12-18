module

public import MandelbrotArea.RescaleWide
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
# The last large slope leaves a single isolated zero over a full interval of depths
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

/-- The last significant step has all later slopes small, and
the new outer disk at its endpoint is free of possible future zeros. -/
public theorem end_free (l : j < n) (p : slope L j = 1) (a : 64*ε ≤ 1)
    (b : 1 ≤ B) (k : 4*π < R) (m : 2*(Real.log B + π) < R)
    (g : j+1+q < n) (y0 : (quad c)^[q] y = 0) :
    B*sqsize c w j < dist y c := by
  apply h.no_hit l g b (by simpa [p]) (by rwa [p,mul_one]) _ y0
  rcases h.doubling (by omega : j < j+1+q) g (by linarith only [a,p,h.error])
    (by rwa [p,mul_one]) with v|v
  · exact v
  linarith only [a,p,v,h.small _ g]

public theorem later_free (l : j < n) (p : slope L j = 1) (a : 64*ε ≤ 1)
    (b : 1 ≤ B) (k : 4*π < R) (u : 64*ε ≤ slope L i)
    (m : 2*(Real.log B + π) < R*slope L i) (e : i < j)
    (g : i+1+q < n) (x : j < i+1+q) (y0 : (quad c)^[q] y = 0) :
    B*sqsize c w i < dist y c := by
  apply h.no_hit (e.trans l) g b u m _ y0
  rcases h.doubling x g (by linarith only [a,p,h.error])
    (by rwa [p,mul_one]) with v|v
  · exact v
  linarith only [a,p,v,h.small _ g]

public theorem large_jump (b : 144 ≤ B) (s : NoShort c n)
    (l : j < n) (q : Step L ε i j) (e : 64*ε ≤ slope L i)
    (k : 2*(Real.log B + π) < R*slope L i) : Jump c w n B i j := by
  have u : i+1 ≤ j := q.lt
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u
  have d := h.large_branch q l (by linarith only [b] : 32 ≤ B) e k
  have g : gap i (i+1+m) = m := by unfold gap; omega
  have v : 3*ε ≤ slope L i := by linarith only [e,h.error]
  refine ⟨q.lt,l,?_,h.grows q l d v s,?_,?_⟩
  · rw [g]; exact d
  · rw [g]; exact h.return_bound q l d v
  exact fun p m z t r ↦ h.annulus_free (q.lt.trans l) (by linarith only [b] : 1 ≤ B)
    (by linarith only [e,h.error]) k t r m

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
