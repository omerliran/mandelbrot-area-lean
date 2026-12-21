module

public import MandelbrotArea.RadialSumPackingPads
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# Separation at all late levels of a finite cycle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

/-- Conditions for disjointness of the external disks at level n. -/
public structure Clear (W : ℕ → ℂ) (h n : ℕ) : Prop where
  small : ratio^n ≤ 1/2
  wide : ∀ j < h, ∀ k < h, j ≠ k → ratio^n ≤ dist (W j) (W k)

public theorem clear_late (a : Angles m h W) :
    ∀ᶠ n in atTop, Clear W h n := by
  have E : ∀ᶠ n in atTop, ∀ j ∈ Iio h, ∀ k ∈ Iio h, j ≠ k → ratio^n ≤ dist (W j) (W k) := by
    apply (eventually_all_finite (finite_Iio h)).mpr
    intro j b
    apply (eventually_all_finite (finite_Iio h)).mpr
    intro k c
    by_cases d : j = k
    · exact Eventually.of_forall fun _ e ↦ (e d).elim
    have t : 0 < dist (W j) (W k) := dist_pos.mpr (fun y ↦ d (a.distinct b c y))
    filter_upwards [time_limit.eventually (Ioc_mem_nhdsGT t)] with n l
    exact fun _ ↦ l.2
  filter_upwards [time_limit.eventually (Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)),E] with n l t
  exact ⟨l.2,t⟩

public lemma Clear.mono (a : Clear W h n) (b : n ≤ k) : Clear W h k :=
  have d := pow_le_pow_of_le_one ratio_pos.le ratio_small.le b
  ⟨d.trans a.small,fun _ p _ q e ↦ d.trans (a.wide _ p _ q e)⟩

public lemma separated (a : Angles m h W)
    (o : Clear W h n) (u : Clear W h i) (b : j < h) (d : k < h)
    (e : (n,j) ≠ (i,k)) :
    Disjoint (pad (W j) (ratio^n)) (pad (W k) (ratio^i)) := by
  rcases lt_trichotomy i n with l|rfl|l
  · apply radial_separation (a.unit _) (a.unit _) (pow_pos ratio_pos _) _ u.small
    rw [← pow_succ]
    exact pow_le_pow_of_le_one ratio_pos.le ratio_small.le l
  · exact angular_separation (pow_pos ratio_pos _) o.small
      (o.wide _ b _ d fun y ↦ e (by rw [y]))
  apply Disjoint.symm
  apply radial_separation (a.unit _) (a.unit _) (pow_pos ratio_pos _) _ o.small
  rw [← pow_succ]
  exact pow_le_pow_of_le_one ratio_pos.le ratio_small.le l

end Packing

end
end MandelbrotArea.Periods.Renorm
