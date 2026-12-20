module

public import MandelbrotArea.RadialSumQuadraticIndexBalance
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

/-!
# Control the repelling parent and attracting child on a common parameter disk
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

open Susceptibility Polynomial
variable {v : Turn} {a₀ b₀ : ℂ}

public lemma interior_mark (V : ↑components) (t : z ∈ ball (0:ℂ) 1) :
    extended V z ∈ layer (period V) ∧
      ∃ a, Attracts (extended V z) a (period V) ∧
        mulAt (extended V z) a (period V) = z := by
  rw [restrict V t]
  refine ⟨period_spec V ?_,?_⟩
  · rw [← Dirichlet.image V]
    exact ⟨_,t,rfl⟩
  have a := (inverseBranch (central V)).multiplier t
  have l : MandelbrotArea.Periods.index (central V)+1 = period V := by
    rw [MandelbrotArea.Periods.index,central_spec,Nat.sub_add_cancel (period_pos V)]
  rw [← l]
  exact ⟨_,a⟩

public theorem adjacent_mark (h : Contact U V v.val (orderOf v.val) R) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∃ b, ExactMark (extended V z) b (period U) ∧
      mulAt (extended V z) b (period U) = R z := by
  obtain ⟨c,y,f,d,m,a,e,A⟩ := (attaches U v.property).attached
  have g : Tendsto R (𝓝 1) (𝓝 (mulAt c y (period U))) := by
    rw [e,← h.attachment]
    exact h.regular.continuousAt
  have r : Tendsto f (𝓝 (mulAt c y (period U))) (𝓝 (c,y)) := a.base ▸ a.an.continuousAt
  have g' := g
  rw [e] at g'
  filter_upwards [g.eventually a.eq,g'.eventually (ball_mem_nhds _ A.pos),
    (r.comp g).eventually (exact_nearby m.exact),h.near] with z t u Y l
  have p : extended V z = (f (R z)).1 := l.symm.trans (A.local_eq u)
  rw [p]
  exact ⟨_,Y t.1,t.2⟩

public theorem adjacent_bound (h : Contact U V v.val (orderOf v.val) R) :
    ∀ᶠ z in 𝓝 (1:ℂ), z ∈ ball (0:ℂ) 1 →
      (period U:ℝ)*kernel (R z ^ orderOf v.val)+(period V:ℝ)*kernel z ≤
        2^period V := by
  filter_upwards [adjacent_mark h] with z y e
  obtain ⟨b,f,g⟩ := y
  obtain ⟨d,a,l,r⟩ := interior_mark V e
  rw [h.periods] at d l r ⊢
  have k := index_balance d l f (g.symm ▸ h.outside z e)
  rw [g,r] at k
  exact k

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
