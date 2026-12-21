module

public import MandelbrotArea.RadialSumAnnulusJacobian
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# A logarithm on the child disk and across its attachment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}
variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}

public lemma same_derivative (s : IsOpen S) (a : AnalyticOnNhd ℂ f S)
    (b : AnalyticOnNhd ℂ g S) (e : ∀ z ∈ S, Complex.exp (f z) = Complex.exp (g z)) :
    EqOn (deriv f) (deriv g) S := by
  intro z h
  have k : (fun z ↦ Complex.exp (f z)) =ᶠ[𝓝 z] fun z ↦ Complex.exp (g z) :=
    (s.eventually_mem h).mono e
  have y := k.deriv_eq
  rw [(a z h).differentiableAt.hasDerivAt.cexp.deriv,
    (b z h).differentiableAt.hasDerivAt.cexp.deriv,e z h] at y
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) y

/-- Extend the logarithm through the contact, prescribing its value there. -/
public theorem analytic_log (a : AnalyticOnNhd ℂ f (ball 0 1))
    (b : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) (l : AnalyticAt ℂ f 1) (n : f 1 ≠ 0) :
    ∃ g, AnalyticOnNhd ℂ g (ball 0 1) ∧ AnalyticAt ℂ g 1 ∧
      g 1 = Complex.log (f 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, f z = Complex.exp (g z)) ∧
      f =ᶠ[𝓝 1] fun z ↦ Complex.exp (g z) := by
  obtain ⟨g,y,_,v⟩ := a.exists_log b
  obtain ⟨r,u,m⟩ := Metric.eventually_nhds_iff.mp
    (l.eventually_analyticAt.and (l.continuousAt.eventually_ne n))
  have h : AnalyticOnNhd ℂ f (ball 1 r) := fun x j ↦ (m j).1
  obtain ⟨L,j,k,q⟩ := h.exists_log (fun x i ↦ (m i).2)
  let S := ball (0:ℂ) 1 ∩ ball (1:ℂ) r
  have o : IsOpen S := isOpen_ball.inter isOpen_ball
  have C : IsPreconnected S := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have x := y.mono (show S ⊆ ball (0:ℂ) 1 from inter_subset_left)
  have z := j.mono (show S ⊆ ball (1:ℂ) r from inter_subset_right)
  have E := same_derivative o x z (fun w t ↦ (v w t.1).symm.trans (q w t.2))
  obtain ⟨c,d⟩ := o.exists_eq_add_of_deriv_eq C x.differentiableOn z.differentiableOn E
  have Y : (1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_one]
  obtain ⟨p,i,t⟩ := mem_closure_iff_nhds.mp Y _ (ball_mem_nhds _ u)
  have zero : Complex.exp c = 1 := by
    have e := v p t
    rw [d (show p ∈ S from ⟨t,i⟩),Complex.exp_add,← q p i] at e
    exact mul_left_cancel₀ (b p t) (e.symm.trans (mul_one _).symm)
  let G (z : ℂ) := if z ∈ ball (1:ℂ) r then L z else g z-c
  have near : G =ᶠ[𝓝 1] L :=
    (isOpen_ball.eventually_mem (mem_ball_self (x:=(1:ℂ)) u)).mono fun _ e ↦ ite_eq_left e
  have agree (w : ℂ) (s : w ∈ ball (0:ℂ) 1) : G w = g w-c := by
    unfold G
    split
    · rename_i e
      rw [d (show w ∈ S from ⟨s,e⟩),add_sub_cancel_right]
    rfl
  refine ⟨G,?_,(j _ (mem_ball_self u)).congr near.symm,near.eq_of_nhds.trans k,?_,?_⟩
  · intro w s
    have A : AnalyticAt ℂ (fun z ↦ g z-c) w := (y w s).sub analyticAt_const
    exact A.congr ((isOpen_ball.eventually_mem s).mono (fun _ e ↦ (agree _ e).symm))
  · intro w s
    rw [agree w s,Complex.exp_sub,zero,div_one,← v w s]
  filter_upwards [near,ball_mem_nhds (1:ℂ) u] with w e f
  rw [e,← q w f]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
