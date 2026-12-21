module

public import MandelbrotArea.RadialSumPackingSeparate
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
# Dynamical Koebe disks and ray displacements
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

/-- Radius of the Koebe disk in the dynamical plane. -/
@[expose] public def radius (c w : ℂ) (t : ℝ) :=
  t/8192 * ‖deriv (external c) (node w t)‖ / 4

public lemma radius_pos (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (q : t ≤ 1/2) :
    0 < radius c w t := by
  have m := mem_ball_self (x:=node w t) (by positivity : 0 < t/4)
  have d := norm_pos_iff.mpr (((slice_inj s).mono (room u e q)).deriv_ne_zero
    isOpen_ball m (slice_analytic s _ (room u e q m)))
  unfold radius
  positivity

public lemma contained (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (q : t ≤ 1/2) :
    ball (path c w t) (radius c w t) ⊆ external c '' pad w t :=
  koebe_quarter' ((slice_analytic s).mono (pad_room u e q))
    ((slice_inj s).mono (pad_room u e q))

public lemma far (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (q : t ≤ 1/2)
    (b : p ∈ body c) : 2048 * radius c w t ≤ dist (path c w t) p := by
  have a := room u e q
  have j : t/4 * ‖deriv (external c) (node w t)‖ / 4 ≤ dist p (path c w t) := by
    by_contra! l
    obtain ⟨z,d,v⟩ := koebe_quarter' ((slice_analytic s).mono a)
      ((slice_inj s).mono a) (mem_ball.mpr l)
    exact avoid s b (by rw [slice_value s (a d).1 (a d).2]; exact (a d).2) v
  rw [dist_comm] at j
  unfold radius
  linarith only [j]

public lemma shift (s : c ∈ M) (u : ‖w‖ = 1) (e : 0 < t) (q : t ≤ 1/2) :
    dist (path c w (t*ratio)) (path c w t) ≤ 256 * radius c w t := by
  have a := room u e q
  have j := node_step u e.le q
  have k : 8*dist (node w (t*ratio)) (node w t) < t/4 := by linarith
  have b := (Visits.physical_growth ((slice_analytic s).mono a)
    ((slice_inj s).mono a) k).1
  apply b.trans
  unfold radius
  linarith only [mul_le_mul_of_nonneg_right j (norm_nonneg (deriv (external c) (node w t)))]

end Packing

end
end MandelbrotArea.Periods.Renorm
