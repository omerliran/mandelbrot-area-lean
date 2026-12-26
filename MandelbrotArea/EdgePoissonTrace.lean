module

public import MandelbrotArea.EdgePoissonData
public import MandelbrotArea.EdgePoissonAffine
public import MandelbrotArea.EdgePoissonAnalytic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

/-!
# Continuous boundary values of the real Poisson integral
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {h₁ h₂ V₁ V₂ : ℂ → ℝ}

open MandelbrotArea.Faber.Noise

/-- An affine barrier controls the approach from the full disk,
without a nontangential restriction. -/
public theorem smooth_limit (i : b ∈ sphere 0 R) (l : ContinuousOn h₁ (sphere 0 R)) :
    Tendsto (smooth R h₁) (𝓝[ball 0 R] b) (𝓝 (h₁ b)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro δ t
  obtain ⟨A,a⟩ := support_bound i l (half_pos t)
  have c : Continuous (fun z => δ / 2 + A * support R b z) := by
    unfold support
    fun_prop
  have r : δ / 2 + A * support R b b < δ := by
    rw [support_zero i,mul_zero,add_zero]
    exact half_lt_self t
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (c.continuousAt.eventually (gt_mem_nhds r))] with z j k
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (smooth_bound j l a) k

/-- Solve the Dirichlet problem with one analytic function and
a continuous extension of just its real part. -/
public theorem dirichlet (p : 0 < R) (l : ContinuousOn h₁ (closedBall 0 R)) :
    ∃ G : ℂ → ℂ, ∃ V : ℂ → ℝ, RealTrace R h₁ G V := by
  have s := l.mono sphere_subset_closedBall
  obtain ⟨G,a,e⟩ := smooth_real p s
  let B := ball (0:ℂ) R
  let V := fun z => if z ∈ B then smooth R h₁ z else h₁ z
  have r : ∀ z ∈ sphere (0:ℂ) R, z ∉ B := by
    intro z i j
    exact (mem_ball.mp j).ne (mem_sphere.mp i)
  have c : ContinuousOn (smooth R h₁) B :=
    (Complex.continuous_re.comp_continuousOn a.continuousOn).congr e
  refine ⟨G,V,a,?_,fun z i => (ite_eq_left i).trans (e i),fun z i => ite_eq_right (r z i)⟩
  refine ContinuousOn.if' (p:=fun z => z ∈ B) ?_ ?_
    (c.mono inter_subset_right) (l.mono inter_subset_left)
  · intro z j
    have i := frontier_ball_subset_sphere (show z ∈ frontier (ball 0 R) from j.2)
    rw [ite_eq_right (r z i)]
    exact (smooth_limit i s).mono_left (nhdsWithin_mono _ inter_subset_right)
  · intro z j
    have i := frontier_ball_subset_sphere (show z ∈ frontier (ball 0 R) from j.2)
    rw [ite_eq_right (r z i)]
    exact (l z j.1).mono inter_subset_left

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
