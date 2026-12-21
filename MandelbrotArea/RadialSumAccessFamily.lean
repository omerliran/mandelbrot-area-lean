module

public import MandelbrotArea.RadialSumAccessOrbit
public import MandelbrotArea.AllSatellites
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
# Marked repelling cycles over a parameter disk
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

/-- The analytic parameter, periodic point and multiplier in disk coordinates. -/
public structure Family (m : ℕ) (f g F : ℂ → ℂ) : Prop where
  pos : 0 < m
  parameter : AnalyticOnNhd ℂ f (ball 0 1)
  marked : AnalyticOnNhd ℂ g (ball 0 1)
  connected : ∀ x ∈ ball (0:ℂ) 1, f x ∈ M
  cycle : ∀ x ∈ ball (0:ℂ) 1, point (f x) (g x) m = g x
  multiplier : ∀ x ∈ ball (0:ℂ) 1, mulAt (f x) (g x) m = F x
  repels : ∀ x ∈ ball (0:ℂ) 1, 1 < ‖F x‖

public lemma Family.body_mem (D : Family m f g F) (a : x ∈ ball (0:ℂ) 1) :
    g x ∈ body (f x) := periodic_body (D.connected _ a) D.pos (D.cycle _ a)

public lemma Family.analytic (D : Family m f g F) : AnalyticOnNhd ℂ F (ball 0 1) := by
  intro z h
  have t : (NeutralCycle.weight m ∘ fun x ↦ (f x,g x)) =ᶠ[𝓝 z] F :=
    (isOpen_ball.eventually_mem h).mono fun _ u ↦ D.multiplier _ u
  exact ((NeutralCycle.an_weight m _).comp
    ((D.parameter z h).prod (D.marked z h))).congr t

/-- Analytic continuation from a germ at the attaching point. -/
public lemma from_attachment (a : AnalyticOnNhd ℂ f (ball 0 1))
    (b : AnalyticOnNhd ℂ g (ball 0 1)) (j : AnalyticAt ℂ g 1)
    (l : f =ᶠ[𝓝 1] g) : EqOn f g (ball 0 1) := by
  let S := insert (1:ℂ) (ball 0 1)
  have H : IsPreconnected S :=
    (convex_ball (0:ℂ) 1).isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr norm_one.le) subset_closure)
  have A : AnalyticOnNhd ℂ f S := by
    rintro x (rfl|t)
    · exact j.congr l.symm
    exact a _ t
  have B : AnalyticOnNhd ℂ g S := by
    rintro x (rfl|t)
    · exact j
    exact b _ t
  exact (A.eqOn_of_preconnected_of_eventuallyEq B H (mem_insert _ _) l).mono (subset_insert _ _)

end Access

end
end MandelbrotArea.Periods.Renorm
