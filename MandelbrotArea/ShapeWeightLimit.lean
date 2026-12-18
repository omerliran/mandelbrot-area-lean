module

public import MandelbrotArea.ShapeWeights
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
A uniform tail bound for the rescaled atomic masses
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

@[expose] public def budget : ℝ := 2 * volume.real (closedBall (0:ℂ) 4)

public lemma cut (H : ↑components) (p : 0 < k) :
    errorSum H ≤ (∑ j ∈ Finset.range k, |localArea H j - Periods.area j| / j) + budget/k := by
  let f := fun j ↦ localArea H j + Periods.area j
  have g := (local_sum H).1.add original_sum.1
  have u : Summable f := g.summable
  have b (i : ℕ) : 0 ≤ f i := add_nonneg measureReal_nonneg (area_nonneg _)
  have m : (∑' i : ℕ, f (i+k)) ≤ budget := by
    have j : 0 ≤ ∑ i ∈ Finset.range k, f i := Finset.sum_nonneg (fun i _ ↦ b i)
    have s : (∑' i, f i) ≤ budget := by
      change (∑' i, (localArea H i + Periods.area i)) ≤ _
      rw [g.tsum_eq,budget,two_mul]
      exact add_le_add (local_sum H).2 original_sum.2
    rw [← u.sum_add_tsum_nat_add k] at s
    linarith only [j,s]
  rw [errorSum,← (error_sum H).sum_add_tsum_nat_add k]
  refine add_le_add le_rfl (le_trans ?_ (div_le_div_of_nonneg_right m (by positivity)))
  rw [← tsum_div_const]
  refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff k).mpr (error_sum H))
    (((summable_nat_add_iff k).mpr u).div_const _)
  intro i
  apply (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0 < (k:ℝ))
    (show (k:ℝ) ≤ ↑(i+k) by push_cast; simp)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have d := abs_sub (localArea H (i+k)) (Periods.area (i+k))
  rw [abs_of_nonneg (show 0 ≤ localArea H (i+k) from measureReal_nonneg),
    abs_of_nonneg (area_nonneg _)] at d
  exact d

public theorem weight_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {U : ι → ↑components} {radii : ι → ℝ} (v : ∀ᶠ i in l, Window (U i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (U i)) l atTop) :
    Tendsto (fun i ↦ errorSum (U i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε t
  obtain ⟨k,g⟩ := exists_nat_gt (max 0 (budget/(ε/2)))
  have p : 0 < k := by exact_mod_cast (max_lt_iff.mp g).1
  have q : budget/k < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (half_pos t)).mp (max_lt_iff.mp g).2]
  have f : Tendsto (fun i ↦ ∑ j ∈ Finset.range k,
      |localArea (U i) j - Periods.area j| / j) l (𝓝 0) := by
    have m := tendsto_finsetSum (Finset.range k) fun j _ ↦
      ((layer_limit v h j).sub_const (Periods.area j)).abs.div_const (j:ℝ)
    simpa only [sub_self,abs_zero,zero_div,Finset.sum_const_zero,localArea] using m
  filter_upwards [f.eventually_lt_const (half_pos t)] with i d
  have z : 0 ≤ errorSum (U i) := tsum_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z]
  linarith only [d,q,cut (U i) p]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
