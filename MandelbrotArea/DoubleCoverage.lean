module

public import MandelbrotArea.DoubleSpacing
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
Coverage from spacing at shorter and doubled periods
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

open LevelLog Schottky
open Complex (exp)
namespace Double
variable {h F : ℂ → ℂ} {d M : ℝ}

open Cluster

public theorem coverage (s : c ∉ attracting) (l : 0 < δ) (v :
    ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
      Spaced H (δ * dist c (central H).val)) : Ample c := by
  have t := cost_pos
  apply infinite_scores (show 0 < (cost/δ)^2 by positivity)
  intro f
  have k := (f.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨H,y,u⟩,b⟩ := (v.and_eventually k).exists
  have j : dist c (central H).val * jac H ≤ cost/δ := by
    rw [le_div_iff₀ l]
    linarith only [u.bound (mul_pos l (center_dist_pos s H))]
  exact y.not_gt (b H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le) j 2))

public theorem finite_sets (L : ℝ) (l : 0 < L) (v :
    ∀ᶠ n in atTop, ∃ I : Finset (↑components), I.card = n ∧ ∀ H ∈ I, ∃ R,
      0 < R ∧ dist c (central H).val ^ 2 ≤ L * n * R^2 ∧ Spaced H R) :
    Ample c := by
  have t := cost_pos
  refine ⟨L * cost^2,by positivity,?_⟩
  filter_upwards [v] with n m
  obtain ⟨I,j,w⟩ := m
  refine ⟨I,j,fun H b ↦ ?_⟩
  obtain ⟨R,p,z,f⟩ := w _ b
  have a := pow_le_pow_left₀ (mul_nonneg p.le (jac_pos H).le) (f.bound p) 2
  apply (mul_le_mul_of_nonneg_left (center_estimate H).2
    (sq_nonneg (dist c (central H).val))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg (jac H)),
    mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ L*n)]

public theorem neighbors (s : c ∉ attracting) (v : ¬Ample c) (p : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Nearest c n H →
      ∃ G : ↑components, (period G < period H ∨ period G = 2*period H) ∧
        dist (central G).val (central H).val < δ * dist c (central H).val := by
  by_contra! w
  have k := cost_pos
  apply v
  apply nearest_coverage s (show 0 < cost/δ by positivity)
  refine w.mono ?_
  rintro n ⟨H,t,b⟩
  refine ⟨H,t,?_⟩
  have u : Spaced H (δ * dist c (central H).val) := b
  rw [le_div_iff₀ p]
  linarith only [u.bound (mul_pos p (center_dist_pos s H))]

end Double

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
