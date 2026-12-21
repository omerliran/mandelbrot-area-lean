module

public import MandelbrotArea.RadialSumPackingPair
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
# The limiting rotation and the logarithmic disk at attachment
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

public lemma edge_filter : (𝓝[ball (0:ℂ) 1] 1).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.mpr norm_one.le

/-- A multiplier approaching the unit circle forces the limiting
rotation to have order dividing the angle period. -/
public theorem rotation (A : Family m f g F) (u : Rays m h W f g)
    (a : ContinuousAt F 1) (b : ‖F 1‖ = 1) : F 1 ^ h = 1 := by
  let c := 𝓝[ball (0:ℂ) 1] 1
  have : c.NeBot := edge_filter
  have r : Tendsto F c (𝓝 (F 1)) := a.continuousWithinAt
  have t := ((tendsto_const_nhds (x:=(1:ℝ))).min (((r.pow h).sub_const 1).norm.div_const 2)).pow 2
  have l := ((r.norm.log (by rw [b]; exact one_ne_zero)).const_mul rate).const_mul
    ((width m:ℝ)*h)
  have i := le_of_tendsto_of_tendsto t l (by
    filter_upwards [self_mem_nhdsWithin] with x e
    have k := (state_at A u e).angle_test
    rwa [A.multiplier _ e] at k)
  rw [b,Real.log_one,mul_zero,mul_zero] at i
  by_contra d
  have k := norm_pos_iff.mpr (sub_ne_zero.mpr d)
  exact (sq_pos_of_pos (lt_min one_pos (half_pos k))).not_ge i

public theorem edge (A : Family m f g F) (u : Rays m h W f g)
    (a : ContinuousAt F 1) (b : ‖F 1‖ = 1) (d : ContinuousOn G (ball 0 1))
    (j : ContinuousAt G 1) (l : ∀ z ∈ ball (0:ℂ) 1, Complex.exp (G z) = F z)
    (e : x ∈ ball (0:ℂ) 1) :
    h*‖G x-G 1‖^2 ≤ 2*(width m:ℝ)*rate * Real.log ‖F x‖ := by
  let c := 𝓝[ball (0:ℂ) 1] 1
  have : c.NeBot := edge_filter
  have r : Tendsto F c (𝓝 (F 1)) := a.continuousWithinAt
  have v : Tendsto G c (𝓝 (G 1)) := j.continuousWithinAt
  have t := (((v.const_sub (G x)).norm).pow 2).const_mul (h:ℝ)
  have k := ((r.norm.log (by rw [b]; exact one_ne_zero)).const_add (Real.log ‖F x‖)).const_mul
    (2*(width m:ℝ)*rate)
  have i := le_of_tendsto_of_tendsto t k ((show ∀ᶠ y in c, y ∈ ball (0:ℂ) 1 from self_mem_nhdsWithin).mono
    fun _ y ↦ pair A u d l e y)
  rwa [b,Real.log_one,add_zero] at i

end Packing

end
end MandelbrotArea.Periods.Renorm
