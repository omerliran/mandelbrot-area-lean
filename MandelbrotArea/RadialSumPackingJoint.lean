module

public import MandelbrotArea.RadialSumPackingRadial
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
# Joint convergence of secant factors in the satellite parameter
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

/-- Joint convergence in the multiplier parameter and the depth of a ray. -/
public lemma joint_limit (A : Family m f g F) (u : Rays m h W f g)
    (b : x ∈ ball (0:ℂ) 1) (j : ℕ) :
    Tendsto (fun y : ℕ × ℂ ↦ X (f y.2) m W (y.1+1) 0 j) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  obtain ⟨r,p,q⟩ := exists_between (mem_ball_zero_iff.mp b)
  have t := u.land j r ((norm_nonneg _).trans p.le) q
  have e := time_limit.comp ((index_limit A.pos 0).comp (tendsto_add_atTop_nat 1))
  have H : Tendsto (fun y : ℕ × ℂ ↦ ratio^index m (y.1+1) 0)
      (atTop ×ˢ 𝓝 x) (𝓝[>] 0) := e.comp tendsto_fst
  have d : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have m := d.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr p))
  rw [Metric.tendsto_nhds]
  intro ε k
  have l := H.eventually (Metric.tendstoUniformlyOn_iff.mp t _ (half_pos k))
  have v := Metric.tendsto_nhds.mp ((A.marked _ b).continuousAt.tendsto.comp d) _ (half_pos k)
  filter_upwards [l,v,m] with y a z w
  refine (dist_triangle _ (g y.2) _).trans_lt ?_
  have i := a y.2 (ball_subset_closedBall w)
  rw [dist_comm] at i
  exact (add_lt_add i z).trans_eq (add_halves ε)

public lemma joint_secant (A : Family m f g F) (u : Rays m h W f g)
    (b : x ∈ ball (0:ℂ) 1) (j : ℕ) :
    Tendsto (fun y : ℕ × ℂ ↦
        secant (f y.2) (X (f y.2) m W (y.1+1) 0 j) (g y.2) m)
      (atTop ×ˢ 𝓝 x) (𝓝 (F x)) := by
  have d : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have t := ((A.parameter _ b).continuousAt.tendsto.comp d).prodMk_nhds
    ((joint_limit A u b j).prodMk_nhds ((A.marked _ b).continuousAt.tendsto.comp d))
  have k := ((continuous_secant m).tendsto _).comp t
  rw [← A.multiplier _ b,show mulAt (f x) (g x) m = _ from (secant_diag (f x) (g x) m).symm]
  exact k

end Packing

end
end MandelbrotArea.Periods.Renorm
