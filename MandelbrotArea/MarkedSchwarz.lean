module

public import MandelbrotArea.MarkedGap
public import MandelbrotArea.ApproachSpacing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Relative displacement vanishes linearly at a marked center
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

namespace Based
variable (h : Based a R n g)
include h

public theorem schwarz (v : D ≤ windowRadius R) (m : x ∈ ball a D) (l : i < n) :
    D*dist x (g x) ≤ dist x a * ‖(quad x)^[i] (g x)‖^2 := by
  let W (z : ℂ) := (z-g z)/(post g i z-z)
  have w' (z) : W z = (z-g z)/(post g i z-z) := rfl
  have t : W a = 0 := by rw [w',h.base,sub_self,zero_div]
  have s : ball a D ⊆ ball a (windowRadius R) := ball_subset_ball v
  have b := s.trans (window_sub h.pos)
  have j (z) (w : z ∈ ball a D) := sub_ne_zero.mpr (h.off l z (b w))
  have e : AnalyticOnNhd ℂ W (ball a D) := fun z w ↦
    (analyticAt_id.sub (h.pull.ana _ (b w))).div ((h.hol l _ (b w)).sub analyticAt_id) (j z w)
  have o : MapsTo W (ball a D) (closedBall (W a) 1) := by
    intro z w
    rw [t,mem_closedBall,dist_zero_right,w',norm_div,div_le_iff₀ (norm_pos_iff.mpr (j z w)),
      one_mul,← dist_eq_norm,← dist_eq_norm]
    linarith only [h.control (s w) l,dist_triangle_right (g z) (post g i z) z,
      dist_comm z (g z),dist_nonneg (x:=z) (y:=g z)]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball e.differentiableOn o m
  have q : dist (post g i x) x = ‖(quad x)^[i] (g x)‖^2 := offset _ _ _
  rw [t,dist_zero_right,w',norm_div,div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ (norm_pos_iff.mpr (j x m)) (pos_of_mem_ball m),← dist_eq_norm,← dist_eq_norm,
    q,mul_comm (dist x (g x))] at d
  exact d

end Based

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
