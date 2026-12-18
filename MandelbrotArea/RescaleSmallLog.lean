module

public import MandelbrotArea.RescaleShrink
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
# Comparing logarithms of near and distant obstacles
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

variable {m₀ : Meeting}

public lemma scaled (k : ‖x‖ ≤ M) (p : 0 < d)
    (j : demand M * b ≤ d) (w : s*d = dist (exp x) 1 * b) :
    s < Real.exp (-M)/4 := by
  have h := (norm_nonneg _).trans k
  apply meets h
  have e : dist (exp x) 1 ≤ 1+Real.exp M := by
    rw [dist_comm,dist_eq_norm]
    exact (pole_bounds k).2.2
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,w]
  linarith only [mul_le_mul_of_nonneg_left j (dist_nonneg (x:=exp x) (y:=1)),
    mul_le_mul_of_nonneg_right e p.le]

namespace Strand
variable (hY : Strand m₀ M Y F) (hZ : Strand m₀ M Z G)
include hY hZ

public lemma near_log (q : fee M m₀.H * dist (Y m₀.c) (Z m₀.c) ≤ dist (Y m₀.c) m₀.c) :
    dist (F m₀.c) (G m₀.c) < 1/2 := by
  apply lift_close (convex_closedBall _ _).isPreconnected m₀.loc m₀.center
    hY.cont hZ.cont (hY.zero.trans hZ.zero.symm) hZ.bound
  intro t v
  exact scaled (hZ.bound t v) (dist_pos.mpr (hY.ne (m₀.core.inside v)))
    (hY.small hZ v q) (hY.transfer hZ v)

public lemma away_log (q : fee M m₀.H * dist (Z m₀.c) m₀.c ≤ dist (Y m₀.c) m₀.c) :
    dist (F m₀.c) 0 < 1/2 := by
  have a := (norm_nonneg _).trans (hY.bound _ m₀.center)
  apply lift_close (G:=fun _ ↦ 0) (M:=M) (convex_closedBall _ _).isPreconnected
    m₀.loc m₀.center hY.cont continuousOn_const hY.zero (fun _ _ ↦ by simpa using a)
  intro t v
  rw [Complex.exp_zero]
  exact scaled (hZ.bound t v) (dist_pos.mpr (hY.ne (m₀.core.inside v)))
    (hY.cancel hZ v q) ((hY.weight v).trans (hZ.weight v).symm)

end Strand

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
