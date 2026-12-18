module

public import MandelbrotArea.CoreComparison
public import MandelbrotArea.CenterInradius
public import MandelbrotArea.CrowdGap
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
Uniform lower bounds around an isolated center

Measure a neighborhood in units of reciprocal multiplier derivative.
When the only center through the given period is the one at its origin,
both the transverse quotient and the earlier critical products have
uniform lower bounds with their respective normalizations.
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def Window (H : ↑components) (R : ℝ) :=
  Single (central H).val (central H).val (8*R) (period H-1)

public lemma nearby (h : 2 ≤ R * jac H) :
    ∃ c ∈ ball (central H).val R, c ∉ attracting := by
  by_contra! t
  have k := ReturnRatio.inradius_upper (central H)
  rw [ReturnJet.unitScale,index,central_spec] at k
  have p : R ≤ ReturnRatio.inradius (central H) := by
    apply (le_infDist ReturnRatio.exterior).mpr
    intro x hx
    rw [dist_comm]
    exact le_of_not_gt fun l ↦ hx (all_subset (t x (mem_ball.mpr l)))
  change ReturnRatio.inradius (central H) * jac H ≤ 1 at k
  linarith only [k,h,mul_le_mul_of_nonneg_right p (jac_pos H).le]

public theorem lower :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {H : ↑components} {R : ℝ}, Window H R → 2 ≤ R*jac H →
      ∀ x ∈ ball (central H).val R, 1 ≤ K*R*‖quotient H x‖ := by
  obtain ⟨K,h,b⟩ := core_quotient (L:=2) (by norm_num)
  refine ⟨3*K,by linarith,?_⟩
  intro H R v m x hx
  obtain ⟨c,l,n⟩ := nearby m
  have p := dist_nonneg.trans_lt (mem_ball.mp l)
  have s : ball c (6*R) ⊆ ball (central H).val (8*R) :=
    ball_subset_ball' (by linarith only [mem_ball.mp l,p])
  have y : dist (central H).val c < R := by rw [dist_comm]; exact mem_ball.mp l
  have t : Single c (central H).val (6*R) (period H-1) :=
    ⟨mem_ball.mpr (by linarith),fun z hz ↦ v.free _ (s hz),v.root,fun z hz ↦ v.only _ (s hz)⟩
  have j : Core c (6*R) (3*R) (3*R) 2 := ⟨by positivity,by linarith,by linarith⟩
  have u := b j n t (mem_closedBall.mpr (by linarith)) x
    (mem_ball.mpr (by linarith only [y,p,mem_ball.mp hx,dist_triangle x (central H).val c]))
  linarith only [u]

public theorem earlier :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {H : ↑components} {R : ℝ}, Window H R →
      ∀ x ∈ ball (central H).val R, ∀ i < period H - 1,
        1 ≤ K*‖critical i x * dyn x (period H-1)‖ := by
  obtain ⟨K,k,b⟩ := single_floor 2
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro H R v x hx i l
  have p := dist_nonneg.trans_lt (mem_ball.mp hx)
  have j : Core (central H).val (8*R) R R 2 := ⟨p,by linarith,by linarith⟩
  have y := b j v (mem_closedBall_self p.le) (ball_subset_closedBall hx) i l
  rw [norm_mul,← mul_assoc]
  exact y.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
