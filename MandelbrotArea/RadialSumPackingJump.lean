module

public import MandelbrotArea.RadialSumPackingTiles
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
# Logarithmic displacements controlled by disjoint disks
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

@[expose] public def change (c p w : ℂ) (t : ℝ) : ℂ :=
  (path c w (t*ratio) - p)/(path c w t - p)

/-- Logarithmic displacement, oriented from smaller to larger potential time. -/
@[expose] public def jump (c p w : ℂ) (t : ℝ) := -Complex.log (change c p w t)

public lemma path_ne (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (b : p ∈ body c) :
    path c w t ≠ p :=
  avoid s b (by rw [path_value s u e]; exact Real.exp_lt_one_iff.mpr (by linarith))

public lemma change_ne (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (b : p ∈ body c) :
    change c p w t ≠ 0 := div_ne_zero
  (sub_ne_zero.mpr (path_ne s u (mul_pos e ratio_pos) b))
  (sub_ne_zero.mpr (path_ne s u e b))

public lemma change_near (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (q : t ≤ 1/2)
    (b : p ∈ body c) :
    ‖change c p w t - 1‖ ≤ 256 * radius c w t / dist (path c w t) p ∧
    256 * radius c w t / dist (path c w t) p ≤ 1/2 := by
  have d := path_ne s u e b
  constructor
  · rw [change,div_sub_one (sub_ne_zero.mpr d),sub_sub_sub_cancel_right,norm_div,
      ← dist_eq_norm,← dist_eq_norm]
    exact div_le_div_of_nonneg_right (shift s u e q) dist_nonneg
  rw [div_le_iff₀ (dist_pos.mpr d)]
  linarith only [far s u e q b, radius_pos s u e q]

public lemma slit (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (q : t ≤ 1/2)
    (b : p ∈ body c) : change c p w t ∈ Complex.slitPlane := by
  obtain ⟨a,l⟩ := change_near s u e q b
  have j := (Complex.abs_re_le_norm _).trans (a.trans l)
  rw [Complex.sub_re,Complex.one_re,abs_le] at j
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [j.1]))

public lemma jump_bound (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (q : t ≤ 1/2)
    (b : p ∈ body c) :
    ‖jump c p w t‖ ≤ 384 * (radius c w t / dist (path c w t) p) := by
  obtain ⟨a,l⟩ := change_near s u e q b
  have j := Complex.norm_log_one_add_half_le_self (a.trans l)
  rw [show (1:ℂ)+(change c p w t-1) = change c p w t by ring] at j
  rw [jump,norm_neg]
  rw [mul_div_assoc] at a
  linarith only [a,j]

end Packing

end
end MandelbrotArea.Periods.Renorm
