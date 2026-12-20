module

public import MandelbrotArea.SurgeryRootFloorBlockPrices
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A local dichotomy for fixed blocks
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

variable {α β γ : ℝ} {J : Finset ℤ}

variable {N : ℕ → ℕ}

/-- The first alternative suffices on its own. In the second we
can use the desired estimate inductively on the earlier block. -/
@[expose] public def BlockChoice (c : ℂ) (n m : ℕ) (B : ℝ) :=
  weights c (n+1+m) ≤ B*weights c n ∨
  ∃ j : ℕ, j+1+m ≤ n ∧ block c (n+1) m ≤ B*block c (j+1) m

public lemma heavy_choice (s : InfiniteReturns c) (h : ¬ Light c x)
    (p : 27/4 < B) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, dist (critical (n+1) c) x ≤ r →
      BlockChoice c n m B := by
  obtain ⟨R,u,H⟩ := at_sample s (heavy_mem s h) m
  obtain ⟨d,v,g⟩ := forward_ratio (m:=m) (fun i _ ↦ heavy_regular s h i) p
  let r := min R (min d 1)
  have b : 0 < r := lt_min u (lt_min v one_pos)
  have f : r ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have o : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r/2,half_pos b,?_⟩
  filter_upwards [(divergent s).eventually
    (eventually_ge_atTop (64/r*from_point c x m))] with n t e
  rcases lt_or_ge (64*‖dyn c (n+1)‖) r with a|a
  · exact Or.inr (small_copy s (H.shrink (min_le_left _ _)) e a o
      (fun y z w l ↦ g _ _ (w.trans f) (l.trans f)))
  left
  have Y := g (critical (n+1) c) x ((e.trans (half_lt_self b).le).trans f)
    (by rw [dist_self]; exact v.le)
  have U : ‖dyn c (n+1)‖⁻¹ ≤ 64/r := by
    rw [← one_div,div_le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _)) b,one_mul]
    exact a
  rw [block_split,block_start]
  have W := mul_le_mul_of_nonneg_left t (show 0 ≤ B by linarith only [p])
  linarith only [mul_le_mul_of_nonneg_left Y (by positivity : 0 ≤ 64/r),W,
    mul_le_mul_of_nonneg_right U (from_point_pos c (critical (n+1) c) m).le,
    mul_lt_mul_of_pos_right p (weights_pos c n),weights_pos c n]

public lemma light_step (h : Light c x) (p : 1 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, dist (critical (n+1) c) x ≤ r →
      weights c (n+1) ≤ B*weights c n := by
  have a : 0 < B := by linarith only [p]
  obtain ⟨r,b,t⟩ := h ((B-1)/B) (div_pos (sub_pos.mpr p) a)
  refine ⟨r,b,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually t] with n v l
  have q := v {n+1} (fun i j ↦ by rw [Finset.mem_singleton.mp j]; exact ⟨le_rfl,l⟩)
  rw [Finset.sum_singleton,div_mul_eq_mul_div,le_div_iff₀ a] at q
  linarith only [q,congrArg (fun z ↦ B*z) (weights_step c n)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
