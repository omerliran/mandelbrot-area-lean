module

public import MandelbrotArea.ClusterTrap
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
# The actual period in the trapping disk and its multiplier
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

namespace Grouped
variable (h : Grouped c x j n r) (tiny : 10^24 * ‖(quad c)^[j] x‖^2 ≤ r^2)
    (lo : r * ‖mulAt c x j‖ ≤ 10^6)
include h tiny lo

public lemma into : MapsTo ((quad c)^[j+1]) (ball c (r^2/10^10)) (closedBall c (r^2/10^14)) := by
  intro z m
  rw [mem_closedBall,offset]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (h.contracts tiny lo m) 2]

public lemma actual (m : z ∈ ball c (r^2/10^10)) (b : i < j+1)
    (q : (quad c)^[i+1] z = z) : i = j := by
  by_contra! e
  have t := (h.initial (loose tiny)).prior (i:=j-(i+1))
    (by omega) (h.interior tiny lo m)
  have a : (quad c)^[j] z = (quad c)^[j-(i+1)] z := by
    conv_lhs => rw [← Nat.sub_add_cancel (show i+1 ≤ j by omega),iterate_add_apply,q]
  rw [← a] at t
  linarith only [h.contracts tiny lo m,t,h.pos]

public lemma multiplier (m : z ∈ ball c (r^2/10^10)) : ‖mulAt c z (j+1)‖ ≤ 1/1024 := by
  rw [mulAt_step,norm_mul,norm_mul,Complex.norm_two]
  change 2 * ‖(quad c)^[j] z‖ * ‖mulAt c z j‖ ≤ _
  linarith only [h.trap_slope tiny lo m,
    mul_le_mul_of_nonneg_right (h.contracts tiny lo m) (norm_nonneg (mulAt c z j))]

public theorem captured : ∃ H : ↑components, period H ≤ j+1 ∧
    ∃ w, ‖w‖ ≤ 1/1024 ∧ Dirichlet.g H w = c := by
  have a := sq_pos_of_pos h.pos
  have t : r^2/10^14 < r^2/10^10 := by linarith only [a]
  apply trap_chart_bound (Nat.succ_pos j) (by positivity) t (h.into tiny lo)
  intro z m i b q
  have d := closedBall_subset_ball t m
  rw [h.actual tiny lo d b q]
  exact h.multiplier tiny lo d

end Grouped

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
