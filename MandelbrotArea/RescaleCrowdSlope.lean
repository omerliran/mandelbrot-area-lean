module

public import MandelbrotArea.RescaleCrowdPrune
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
# Separation and derivative of a preimage with a nearby peer
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public theorem short_inverse (h : Expansion.Pullback c 0 n R g) (o : g 0 = x)
    (r : paired {z | (quad c)^[n] z = 0} ε x) : ‖deriv g 0‖ ≤ 4*ε := by
  obtain ⟨y,v,e,t⟩ := r
  by_contra! b
  have w : y ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [mem_ball,o,dist_comm]
    linarith only [t,b]
  obtain ⟨z,m,l⟩ := koebe_quarter h.ana h.inj w
  have Q := h.solves z m
  rw [l,show (quad c)^[n] y = 0 from v,zero_add] at Q
  have u := (mul_eq_zero.mp Q.symm).resolve_left (Complex.ofReal_ne_zero.mpr h.pos.ne')
  rw [u,o] at l
  exact e l.symm

public theorem pair (p : 0 < R) (h : ∀ i < n, R ≤ ‖critical i c‖)
    (w : (quad c)^[n] x = 0) (r : paired {z | (quad c)^[n] z = 0} ε x) :
    R ≤ 4*ε*‖mulAt c x n‖ ∧
    ∃ g, Expansion.Pullback c 0 n R g ∧ g 0 = x ∧ ‖deriv g 0‖ ≤ 4*ε := by
  obtain ⟨g,l,o⟩ := land p w (fun i v ↦ by rw [dist_zero_right];exact h i v)
  have E := short_inverse l o r
  refine ⟨?_,g,l,o,E⟩
  have M := l.slope (mem_ball_self one_pos : (0:ℂ) ∈ disk)
  rw [o,mul_comm] at M
  exact M.ge.trans (mul_le_mul_of_nonneg_right E (norm_nonneg _))

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
