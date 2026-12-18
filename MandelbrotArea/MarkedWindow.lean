module

public import MandelbrotArea.MarkedSpacing
public import MandelbrotArea.ShapeRadial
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
# A center free of collisions along one pull supplies a round isolation window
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

/-- Continuation of the precritical point initially equal to the center.
No continuation property is imposed on any other precritical point. -/
@[expose] public def Continues (H : ↑components) (R : ℝ) :=
  0 < R ∧ ∃ g, Pull (central H).val R (period H-1) g ∧ g (central H) = (central H).val

@[expose] public def size (H : ↑components) (R : ℝ) :=
  Real.sqrt (R/(spacingCost*jac H))/8

public theorem Continues.window (h : Continues H R) : Shape.Window H (size H R) := by
  obtain ⟨p,g,k,w⟩ := h
  have u := cost_pos
  have v := jac_pos H
  have o : 0 < size H R := by unfold size; positivity
  have q {x : ℂ} {i : ℕ} (m : x ∈ ball (central H).val (8*size H R))
      (l : i ≤ period H-1) (e : critical i x = 0) : x = (central H).val := by
    by_contra b
    have d := separation p k w b l e
    have t := mem_ball.mp m
    rw [size,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0),Real.lt_sqrt dist_nonneg,
      lt_div_iff₀ (by positivity)] at t
    rw [jac] at t
    linarith only [t,d]
  refine ⟨mem_ball_self (by positivity),?_,(central_hit H).hit,fun _ m ↦ q m le_rfl⟩
  intro x m i l e
  exact (central_hit H).earlier i l ((q m l.le e) ▸ e)

public theorem normalized (p : 0 < R) (H : ↑components) :
    size H R * jac H = Real.sqrt (R*jac H/spacingCost) / 8 := by
  have u := cost_pos
  have v := jac_pos H
  rw [size,div_mul_eq_mul_div,← Real.sqrt_sq v.le,← Real.sqrt_mul (by positivity)]
  congr 2
  rw [Real.sqrt_sq v.le]
  field_simp

variable {ι : Type*} {s : Filter ι} {U₀ : ι → ↑components} {radii : ι → ℝ}

public theorem extract (v : ∀ᶠ i in s, Continues (U₀ i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U₀ i)) s atTop) :
    ∃ r : ι → ℝ, (∀ᶠ i in s, Shape.Window (U₀ i) (r i)) ∧
      Tendsto (fun i ↦ r i * jac (U₀ i)) s atTop := by
  refine ⟨fun i ↦ size (U₀ i) (radii i),v.mono (fun _ k ↦ k.window),?_⟩
  refine (Real.tendsto_sqrt_atTop.comp (h.atTop_div_const cost_pos)).atTop_div_const
    (by norm_num : (0:ℝ) < 8) |>.congr' ?_
  filter_upwards [v] with i k using (normalized k.1 (U₀ i)).symm

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
