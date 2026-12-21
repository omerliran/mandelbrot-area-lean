module

public import MandelbrotArea.RadialSumAccessAnalytic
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
# Uniform control on positive potential sets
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

open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere

/-- A single bound works at every parameter of the Mandelbrot set. -/
public lemma uniform_bound (l : 0 < t) :
    ∃ A : ℝ, ∀ {c x : ℂ}, c ∈ M → t ≤ value c x → ‖x‖ < A := by
  let S := (closedBall (0 : ℂ) 2 ×ˢ (univ : Set 𝕊)) ∩
    {q | t ≤ uncurry (superF 2).potential q}
  have K : IsCompact S := ((isCompact_closedBall _ _).prod isCompact_univ).inter_right
    (isClosed_le continuous_const (Continuous.potential (superF 2)))
  let F := fun q : ℂ × 𝕊 ↦ q.2.toComplex
  have A : ContinuousOn F S := by
    intro q h
    have a : q.2 ≠ ∞ := by
      intro b
      have u : t ≤ (superF 2).potential q.1 q.2 := h.2
      rw [b,Super.potential_a] at u
      exact l.not_ge u
    obtain ⟨w,e⟩ := OnePoint.ne_infty_iff_exists.mp a
    have r : ContinuousAt OnePoint.toComplex q.2 := by rw [← e]; exact continuousAt_toComplex
    exact (r.comp (f:=Prod.snd) (x:=q) continuousAt_snd).continuousWithinAt
  obtain ⟨B,u⟩ := isBounded_iff_forall_norm_le.mp (K.image_of_continuousOn A).isBounded
  refine ⟨B+1,fun {c x} s y ↦ lt_of_le_of_lt (u x ?_) (lt_add_one B)⟩
  have m : ‖c‖ ≤ 2 := critical_bound s 0
  exact ⟨(c,x),⟨⟨by simpa [mem_closedBall] using m,mem_univ _⟩,y⟩,toComplex_coe⟩

public lemma avoid (s : c ∈ M) (u : p ∈ body c) (l : value c x < 1) : x ≠ p :=
  fun e ↦ l.ne ((congrArg (value c) e).trans ((body_iff s).mp u))

end Access

end
end MandelbrotArea.Periods.Renorm
