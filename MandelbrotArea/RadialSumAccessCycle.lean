module

public import MandelbrotArea.RadialSumAccessMotion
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

/-!
# A common cycle of landing rays throughout a satellite
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

variable {W : ℕ → ℂ}

/-- A fixed cycle of angles landing uniformly over compact subdisks. -/
public structure Rays (m h : ℕ) (W : ℕ → ℂ) (f g : ℂ → ℂ) : Prop extends Angles m h W where
  land : ∀ i, ∀ r : ℝ, 0 ≤ r → r < 1 →
    TendstoUniformlyOn (fun t z ↦ path (f z) (W i) t) g (𝓝[>] 0) (closedBall 0 r)

public theorem Family.rays (D : Family m f g F) :
    ∃ h W, Rays m h W f g := by
  have a := mem_ball_self (x:=(0:ℂ)) (by norm_num : (0:ℝ) < 1)
  obtain ⟨h,W,b,t⟩ := orbit (D.connected _ a) D.pos (D.cycle _ a)
    (by rw [D.multiplier _ a]; exact D.repels _ a)
  exact ⟨h,W,b,fun i _ ↦ D.motion (b.unit i) (t i)⟩

public lemma Rays.at_point (u : Rays m h W f g) (a : x ∈ ball (0:ℂ) 1) (i : ℕ) :
    Tendsto (path (f x) (W i)) (𝓝[>] 0) (𝓝 (g x)) :=
  (u.land i ‖x‖ (norm_nonneg _) (mem_ball_zero_iff.mp a)).tendsto_at
    (mem_closedBall_zero_iff.mpr le_rfl)

/-- Every direct satellite transition admits a single cycle of old
rays on the full open child disk. -/
public theorem satellite_rays {A B : ↑components} (d : NeutralCycle.Child A B w k)
    (t : NeutralCycle.Contact A B w k F) :
    ∃ g h W, Family (period A) (Arc.extended B) g F ∧ Rays (period A) h W (Arc.extended B) g := by
  obtain ⟨g,D⟩ := marking d t
  obtain ⟨h,W,e⟩ := D.rays
  exact ⟨g,h,W,D,e⟩

end Access

end
end MandelbrotArea.Periods.Renorm
