module

public import MandelbrotArea.VisitCluster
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
# A small normalized return gives a strict trapping disk in the slow case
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
include tiny

public lemma loose : ‖(quad c)^[j] x‖^2 ≤ 3*r^2 := by linarith only [tiny,sq_nonneg r]

public lemma short (m : z ∈ ball c (r^2/10^10)) :
    dist z ((quad c)^[j+1] x) ≤ 2*r^2/10^10 := by
  rw [← offset] at tiny
  linarith only [mem_ball.mp m,tiny,dist_triangle_right z ((quad c)^[j+1] x) c,sq_nonneg r]

include h lo

public lemma interior (m : z ∈ ball c (r^2/10^10)) : dist z x * ‖mulAt c x j‖ ≤ 10^8*r := by
  have a : dist z x ≤ 2*r^2 := by
    linarith only [short tiny m,h.scale,dist_triangle z ((quad c)^[j+1] x) x,sq_nonneg r]
  linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg (mulAt c x j)),
    mul_le_mul_of_nonneg_left lo h.pos.le,h.pos]

public lemma trap_slope (m : z ∈ ball c (r^2/10^10)) :
    r * ‖mulAt c z j‖ ≤ 32 := by
  have t := loose tiny
  have d := ((h.initial t).distortion le_rfl (h.interior tiny lo m)).2
  linarith only [mul_le_mul_of_nonneg_left d h.pos.le,h.slow t lo]

public lemma contracts (m : z ∈ ball c (r^2/10^10)) :
    ‖(quad c)^[j] z‖ ≤ r/10^7 := by
  let y := (quad c)^[j+1] x
  have t := loose tiny
  have d := h.initial t
  have a : ‖(quad c)^[j] y‖ ≤ r/10^11 := by
    refine le_of_sq_le_sq ?_ (by linarith only [h.pos])
    unfold y
    linarith only [tiny,h.next t lo,sq_nonneg r]
  have b : r*‖mulAt c y j‖ ≤ 32 := by
    have e := (d.distortion le_rfl (h.close lo)).2
    unfold y
    linarith only [mul_le_mul_of_nonneg_left e h.pos.le,h.slow t lo]
  have q : ball y (100*r^2) ⊆ ball x (102*r^2) :=
    ball_subset_ball' (by unfold y; rw [h.scale]; linarith only [sq_nonneg r])
  have v := d.injective le_rfl (R:=102*r^2) (by
    linarith only [mul_le_mul_of_nonneg_left lo h.pos.le,h.pos])
  have s : dist z y ≤ 2*r^2/10^10 := short tiny m
  have o := (physical_growth ((iterate_entire _ _).mono (subset_univ _)) (v.mono q)
    (z:=z) (by linarith only [s,sq_pos_of_pos h.pos])).1
  rw [(state _ _ _).2.deriv,dist_eq_norm ((quad c)^[j] z)] at o
  change _ ≤ 2 * dist z y * ‖mulAt c y j‖ at o
  linarith only [a,h.pos,o,norm_sub_norm_le ((quad c)^[j] z) ((quad c)^[j] y),
    mul_le_mul_of_nonneg_right s (norm_nonneg (mulAt c y j)),mul_le_mul_of_nonneg_left b h.pos.le]

end Grouped

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
