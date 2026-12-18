module

public import MandelbrotArea.CubicInside
public import MandelbrotArea.OmittedGrowth
public import MandelbrotArea.CenterPotential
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
# Finding the component of a deep polynomial sublevel point

The loss is logarithmic in the number of completed circuits. The second
estimate compares distance from an exterior point to the center with
distance to the given sublevel point.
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

@[expose] public def DeepPoint (x : ℂ) (n : ℕ) : Prop :=
  2 * ((n:ℝ)+1)^3 * ‖dyn x n‖ < 1

public lemma depth (e : ‖z‖^k < 1/2) :
    0 < k ∧ 1/(2*(k:ℝ)) < 1 - ‖z‖ := by
  have p : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at e
    norm_num at e
  have t := one_add_mul_le_pow (show -2 ≤ ‖z‖-1 by linarith [norm_nonneg z]) k
  rw [add_sub_cancel] at t
  exact ⟨p,(div_lt_iff₀ (by positivity)).mpr (by linarith only [t,e])⟩

public lemma stretch_cost (p : 0 < k) (e : 1/(2*(k:ℝ)) < 1 - ‖z‖) :
    Univalent.stretch ‖z‖ ≤ 16*(k:ℝ)^2 := by
  have l := show 0 < 1-‖z‖ from (by positivity : 0 < 1/(2*(k:ℝ))).trans e
  rw [div_lt_iff₀ (by positivity)] at e
  rw [Univalent.stretch,show (16:ℝ)=4^2 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ l).mpr (by linarith)) _

public theorem DeepPoint.chart (s : DeepPoint x n) :
    ∃ H : ↑components, ∃ z : ℂ, ‖z‖ < 1 ∧ Dirichlet.g H z = x ∧
      0 < n/period H ∧ 1/(2*((n/period H:ℕ):ℝ)) < 1-‖z‖ := by
  have d : x ∈ lemniscate 3 n := by
    change ((n:ℝ)+1)^3 * ‖dyn x n‖ < 1
    unfold DeepPoint at s
    linarith only [s]
  have m := lemniscate_sub le_rfl n d
  rw [← components_cover] at m
  obtain ⟨H,u⟩ := mem_iUnion.mp m
  rw [← Dirichlet.image H] at u
  obtain ⟨z,b,rfl⟩ := u
  have e := mem_ball_zero_iff.mp b
  refine ⟨H,z,e,rfl,depth ?_⟩
  unfold DeepPoint at s
  linarith only [cubic_interior H e n,s]

public lemma center_distance (h : c ∉ attracting) (H : ↑components) (a : ‖z‖ < 1) :
    dist c (central H).val ≤ Univalent.stretch ‖z‖ * dist c (Dirichlet.g H z) := by
  have u : Univalent.Sheet (Dirichlet.g H) :=
    ⟨(inverseBranch (central H)).analytic,(inverseBranch (central H)).injective⟩
  have t : c ∉ Dirichlet.g H '' ball 0 1 := by
    rw [Dirichlet.image]
    exact fun w ↦ h (by rw [← components_cover]; exact mem_iUnion.mpr ⟨_,w⟩)
  have m := u.opposite t a
  rw [show Dirichlet.g H 0 = (central H).val from (inverseBranch (central H)).center,
    dist_comm _ c,dist_comm _ c] at m
  exact m

public theorem DeepPoint.locate (s : DeepPoint x n) (h : c ∉ attracting) :
    ∃ H : ↑components, x ∈ H.val ∧ period H ≤ n ∧
      (dist x (central H).val)^2 * π ≤ volume.real H.val *
        Real.log (2*((n/period H:ℕ):ℝ)) ∧
      dist c (central H).val ≤ 16*((n/period H:ℕ):ℝ)^2 * dist c x := by
  obtain ⟨H,z,a,rfl,p,v⟩ := s.chart
  have k := period_pos H
  refine ⟨H,?_,(Nat.le_div_iff_mul_le k).mp p |>.trans' (by simp),?_,?_⟩
  · rw [← Dirichlet.image]
    exact ⟨z,mem_ball_zero_iff.mpr a,rfl⟩
  · have t := Dirichlet.point_budget H (show 0 < 1/(2*((n/period H:ℕ):ℝ)) by positivity)
      (z:=z) (by linarith only [v])
    rwa [one_div,Real.log_inv,neg_neg] at t
  exact (center_distance h H a).trans (mul_le_mul_of_nonneg_right (stretch_cost p v) dist_nonneg)

end
end MandelbrotArea.Periods.Renorm.Visits
