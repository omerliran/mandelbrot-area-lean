module

public import MandelbrotArea.CubicTransit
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
# Moving away from all finite lists of centers

The logarithmic scale diverges. Thus an isolated component at arbitrarily
late times cannot keep being supplied by a finite list.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

public lemma other_component (H : ↑components) : ∃ G : ↑components, G ≠ H := by
  have h : (0:ℂ) ∈ centers := ⟨0,rfl⟩
  have k : (-1:ℂ) ∈ centers := ⟨1,by norm_num [critical]⟩
  let A := componentOf ⟨0,h⟩
  let B := componentOf ⟨-1,k⟩
  have d : A ≠ B := by
    intro e
    have t : (0:ℂ) = -1 := congrArg Subtype.val (center_bijection.1 e)
    norm_num at t
  by_cases a : A = H
  · exact ⟨B,fun e ↦ d (a.trans e.symm)⟩
  exact ⟨A,a⟩

public lemma scale_tendsto (a : 1 ≤ C) :
    Tendsto (scaleFactor C) atTop atTop := by
  have p := one_pos.trans_le a
  have k : Tendsto (spread C) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ ↦ (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    have y := pow_le_pow_right₀ (show (1:ℝ) ≤ n+1 by simp) (by decide : 1 ≤ 3)
    rw [pow_one] at y
    unfold spread
    exact (show (n:ℝ) ≤ 16*((n:ℝ)+1)^3 by linarith).trans
      (le_mul_of_one_le_right (by positivity) a)
  apply tendsto_atTop_mono _ (Real.tendsto_log_atTop.comp k)
  intro n
  change Real.log (spread C n) ≤ 16 * (1 + Real.log (spread C n))
  linarith only [Real.log_nonneg (spread_one a n).le]

public theorem no_fixed_room (a : 1 ≤ C) (s : c ∉ attracting) (H : ↑components) :
    ∀ᶠ n : ℕ in atTop, ¬ Room c C n H := by
  obtain ⟨G,t⟩ := other_component H
  have d := center_dist_pos s H
  have b := ((scale_tendsto a).atTop_mul_const d).eventually_gt_atTop
    (dist c (central G).val)
  filter_upwards [b,eventually_ge_atTop (period G)] with n m p v
  have u := v.2 G t p
  have y : 1 ≤ 16 * ((period H/period G+1:ℕ):ℝ)^2 := by
    push_cast
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by simp))
  exact m.not_ge ((le_mul_of_one_le_left (dist_nonneg.trans m.le) y).trans u)

public lemma infinite_scores {B : ℝ} (b : 0 < B)
    (h : Set.Infinite {H : ↑components | score c H ≤ B}) : Ample c := by
  let e := h.natEmbedding _
  refine ample_of_scores (fun i ↦ (e i).val) (Subtype.val_injective.comp e.injective) b
    (fun i ↦ ?_)
  exact (show score c (e i).val ≤ B from (e i).property).trans
    (le_mul_of_one_le_right b.le (by simp))

public theorem room_coverage (a : 1 ≤ C) (s : c ∉ attracting)
    (v : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Room c C n H) :
    Ample c := by
  have w := one_pos.trans_le a
  apply infinite_scores (show 0 < (C * Real.exp 1 ^ 2)^2 by positivity)
  intro t
  have k := (t.eventually_all (p:=fun H n ↦ ¬Room c C n H)).mpr
    (fun H _ ↦ no_fixed_room a s H)
  obtain ⟨n,⟨u,H,p⟩,q⟩ := (v.and_eventually k).exists
  exact q H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
    (p.comparison a s u) 2) p

end
end MandelbrotArea.Periods.Renorm.Visits
