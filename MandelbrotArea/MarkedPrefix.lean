module

public import MandelbrotArea.ApproachInverse
public import MandelbrotArea.PhysicalGrowth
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
# An isolated close visit along an arbitrary dynamical orbit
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

/-- The scale is in the plane of the critical point. -/
public structure Prefix (c x : ℂ) (j : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  start : dist x c ≤ 4*r^2
  far : ∀ i < j, 10^75*r ≤ ‖(quad c)^[i] x‖
  finish : ‖(quad c)^[j] x‖ ≤ 2*r

namespace Prefix
variable (h : Prefix c x j r)
include h

public lemma approach : Clearance.Approach c x j (10^12*r) := by
  refine ⟨by linarith only [h.pos],?_,fun i l ↦ ?_,?_⟩
  · linarith only [h.start,sq_nonneg r]
  · linarith only [h.far i l,h.pos]
  · linarith only [h.finish,h.pos]

public lemma end_disk :
    ball ((quad c)^[j] x) (10^12*r) ⊆ ball 0 (128*(10^12*r)) :=
  ball_subset_ball' (by rw [dist_zero_right]; linarith only [h.pos,h.finish])

public lemma regular : 0 < ‖mulAt c x j‖ := by
  obtain ⟨g,u,a⟩ := h.approach.inverse
  have b := u.derivative (h.end_disk (mem_ball_self h.approach.pos))
  rw [a] at b
  exact norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one b)

/-- The normalization is expressed as a product to avoid divisions when
the derivative varies with the orbit. -/
public lemma contains {g : ℂ → ℂ} (u : CentralInverse c j (128*(10^12*r)) g)
    (a : g ((quad c)^[j] x) = x) (b : R*‖mulAt c x j‖ ≤ 10^11*r) :
    ball x R ⊆ g '' ball 0 (128*(10^12*r)) := by
  have q := congrArg norm (u.derivative (h.end_disk (mem_ball_self h.approach.pos)))
  rw [a,norm_mul,norm_one] at q
  change ‖mulAt c x j‖ * _ = _ at q
  apply subset_trans _ (image_mono h.end_disk)
  apply subset_trans _ (koebe_quarter' (u.ana.mono h.end_disk) (u.inj.mono h.end_disk))
  rw [a]
  apply ball_subset_ball
  apply le_of_mul_le_mul_right _ h.regular
  linarith only [b,congrArg (r*·) q,h.pos]

public lemma injective (l : i ≤ j) (b : R * ‖mulAt c x j‖ ≤ 10^11*r) :
    InjOn ((quad c)^[i]) (ball x R) := by
  obtain ⟨g,u,a⟩ := h.approach.inverse
  have t := h.contains u a b
  intro z m y v e
  have w : (quad c)^[j] z = (quad c)^[j] y := by
    rw [← Nat.sub_add_cancel l,iterate_add_apply,e,iterate_add_apply]
  obtain ⟨q,d,rfl⟩ := t m
  obtain ⟨w',d',rfl⟩ := t v
  rw [u.inv _ d,u.inv _ d'] at w
  exact congrArg _ w

end Prefix

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
