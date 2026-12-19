module

public import MandelbrotArea.RadialSumCandidateFourControl
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A rational test for all analytic enclosure conditions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

namespace Probe

@[expose] public def Bound (z : ℂ) (x : ℝ) :=
  0 ≤ x ∧ Complex.normSq z ≤ x^2

public lemma Bound.le (b : Bound z x) : ‖z‖ ≤ x := by
  apply le_of_sq_le_sq _ b.1
  rw [Complex.sq_norm]
  exact b.2

public theorem certify (p : Probe)
    (U V A1 A2 A3 A4 A5 B1 B2 B3 D1 F3 : ℝ)
    (hr : 0 < p.r) (hu : p.u ≠ 0)
    (a : A1^2 ≤ Complex.normSq p.a1)
    (u : Bound p.u U) (v : Bound p.v V)
    (a₂ : Bound p.a2 A2) (a₃ : Bound p.a3 A3)
    (a₄ : Bound p.a4 A4) (a₅ : Bound p.a5 A5)
    (b₁ : Bound p.b1 B1) (b₂ : Bound p.b2 B2) (b₃ : Bound p.b3 B3)
    (d₁ : Bound p.d1 D1)
    (f₀ : Bound p.f0 0.000001) (f₁ : Bound p.f1 0.000001)
    (f₂ : Bound p.f2 0.000001) (f₃ : Bound p.f3 F3)
    (hl : 2*p.loss U V A2 A3 A4 A5 B1 B2 B3 D1 0.000001 0.000001 0.000001 F3 <
      A1*p.r) (hw : 0 ≤ p.R-p.r) (hc : U^2+4*V^2 ≤ (p.R-p.r)^2) : p.Valid := by
  have hm : A1 ≤ ‖p.a1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm]
    exact a
  have h₁ := u.le
  have h₂ := v.le
  have h₃ := a₂.le
  have h₄ := a₃.le
  have h₅ := a₄.le
  have h₆ := a₅.le
  have h₇ := b₁.le
  have h₈ := b₂.le
  have h₉ := b₃.le
  have h₁₀ := d₁.le
  have h₁₁ := f₀.le
  have h₁₂ := f₁.le
  have h₁₃ := f₂.le
  have h₁₄ := f₃.le
  have e₁ := u.1
  have e₂ := v.1
  have e₃ := a₂.1
  have e₄ := a₃.1
  have e₅ := a₄.1
  have e₆ := a₅.1
  have e₇ := b₁.1
  have e₈ := b₂.1
  have e₉ := b₃.1
  have e₁₀ := d₁.1
  refine ⟨hr,hu,?_,hw,le_trans ?_ hc⟩
  · refine lt_of_le_of_lt ?_ (hl.trans_le (mul_le_mul_of_nonneg_right hm hr.le))
    unfold error loss
    dsimp only
    gcongr
  · gcongr

@[expose] public def reflect (p : Probe) : Probe :=
  ⟨conj p.c,conj p.u,conj p.v,p.r,p.R⟩

public lemma Valid.reflect {p : Probe} (h : p.Valid) : p.reflect.Valid := by
  refine ⟨h.radius,by simpa [Probe.reflect] using h.regular,?_,h.width,?_⟩
  · have ea1 : p.reflect.a1 = conj p.a1 := by
      norm_num [map_ofNat,Probe.reflect,a1]
    have ea2 : p.reflect.a2 = conj p.a2 := by
      norm_num [map_ofNat,Probe.reflect,a2]
    have ea3 : p.reflect.a3 = conj p.a3 := by
      norm_num [map_ofNat,Probe.reflect,a3]
    have ea4 : p.reflect.a4 = conj p.a4 := by
      norm_num [map_ofNat,Probe.reflect,a4]
    have ea5 : p.reflect.a5 = conj p.a5 := by
      norm_num [map_ofNat,Probe.reflect,a5]
    have eb1 : p.reflect.b1 = conj p.b1 := by
      norm_num [map_ofNat,Probe.reflect,b1]
    have eb2 : p.reflect.b2 = conj p.b2 := by
      norm_num [map_ofNat,Probe.reflect,b2]
    have eb3 : p.reflect.b3 = conj p.b3 := by
      norm_num [map_ofNat,Probe.reflect,b3]
    have ed1 : p.reflect.d1 = conj p.d1 := by
      norm_num [map_ofNat,Probe.reflect,d1]
    have ef0 : p.reflect.f0 = conj p.f0 := by
      norm_num [map_ofNat,Probe.reflect,f0,a1,a2,a3,b1,b2,d1]
    have ef1 : p.reflect.f1 = conj p.f1 := by
      norm_num [map_ofNat,Probe.reflect,f1,a1,a2,a3,b1,b2,d1]
    have ef2 : p.reflect.f2 = conj p.f2 := by
      norm_num [map_ofNat,Probe.reflect,f2,a1,a2,a3,b1,b2,d1]
    have ef3 : p.reflect.f3 = conj p.f3 := by
      norm_num [map_ofNat,Probe.reflect,f3,a1,a2,a3,b1,b2,d1]
    simpa only [error,loss,ea1,ea2,ea3,ea4,ea5,eb1,eb2,eb3,ed1,ef0,ef1,ef2,ef3,
      show p.reflect.u = conj p.u by rfl,show p.reflect.v = conj p.v by rfl,
      show p.reflect.r = p.r by rfl,Complex.norm_conj] using h.error_lt
  · simpa [Probe.reflect] using h.cover

end Probe

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
