module

public import MandelbrotArea.PrefixFamily
public import MandelbrotArea.RoutedMotion
public import MandelbrotArea.ClusterMultiplier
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
# Uniqueness of a shorter contact in the fast case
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

public lemma Prefix.route_gap (h : Prefix c x j r) (b : 10^6 < r * ‖mulAt c x j‖)
    (a : Chosen c x y j r) (l : i < j) :
    2 * ‖c-y‖ < ‖y-(quad c)^[i+1] y‖ := by
  have q := pow_le_pow_left₀ (by have := h.pos; positivity) (h.far_chosen a l) 2
  rw [← offset] at q
  have t := h.near_chosen a b
  rw [← dist_eq_norm,← dist_eq_norm,dist_comm c]
  linarith only [q,t,h.start,dist_triangle y x c,dist_triangle_left ((quad c)^[i+1] y) c y,
    dist_comm y ((quad c)^[i+1] y),sq_pos_of_pos h.pos]

variable {s : ℂ → ℝ}

public theorem chosen_route (op : IsOpen U) (k : IsPreconnected U)
    (h : ∀ t ∈ U, Prefix t (g t) j (s t)) (a : ContinuousOn g U) (b : ContinuousOn s U)
    (size : ∀ t ∈ U, ‖t‖ ≤ 3) (big : ∀ t ∈ U, 10^6 < s t * ‖mulAt t (g t) j‖) :
    ∃ Y, Sublevel.Route U j Y ∧
      ∀ t ∈ U, 10^4 * dist (Y t) (g t) < (s t)^2 := by
  obtain ⟨Y,e,t⟩ := selection op h a b
  refine ⟨Y,⟨op,k,e,fun z w ↦ (t z w).hit,size,?_⟩,
    fun z w ↦ (h _ w).near_chosen (t _ w) (big _ w)⟩
  rintro (_|i) l w z m
  · omega
  exact (h z m).route_gap (big z m) (t z m) w

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
