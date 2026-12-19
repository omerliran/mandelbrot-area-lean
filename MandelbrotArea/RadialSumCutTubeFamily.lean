module

public import MandelbrotArea.RadialSumCutTubeLinear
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A finite family of complex-valued densities and its Cauchy transform
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

variable [SFinite μ]

public theorem ae_pole (u : Data μ D X M) :
    ∀ᵐ b : ℂ ∂volume, Integrable (fun w ↦ D w * pole (X w) b) μ := by
  have a (n : ℕ) : ∀ᵐ b : ℂ ∂volume, b ∈ ball 0 n →
      Integrable (fun w ↦ D w * pole (X w) b) μ := by
    have y := (base u 0 n).prod_left_ae
    simp only [uncurry,field,add_zero] at y
    exact (ae_restrict_iff' measurableSet_ball).mp y
  filter_upwards [ae_all_iff.mpr a] with b e
  obtain ⟨n,h⟩ := exists_nat_gt ‖b‖
  exact e n (mem_ball_zero_iff.mpr h)

omit [SFinite μ] in
public theorem on_axis (u : Data μ D X M) :
    Integrable (fun w ↦ D w * axis (X w)) μ := by
  have h : Measurable axis := by
    have e : axis = fun z ↦ if z.im=0 ∧ 0<z.re then (1:ℂ) else 0 := by
      ext1 z
      rw [axis]
      have b : Positive z ↔ z.im=0 ∧ 0<z.re := by
        refine ⟨?_,fun a ↦ ⟨_,a.2,Complex.ext rfl a.1⟩⟩
        rintro ⟨x,v,rfl⟩
        exact ⟨rfl,v⟩
      split_ifs <;> tauto
    rw [e]
    exact Measurable.ite ((measurableSet_eq_fun Complex.measurable_im measurable_const).inter
      (measurableSet_lt measurable_const Complex.measurable_re)) measurable_const measurable_const
  refine u.mass.mul_bdd (c:=1) (h.comp u.factor).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ ?_)
  rw [axis]
  split <;> simp

variable {ι : Type*} {Y E : ι → α → ℂ} {S : Finset ι}

@[expose] public def row (S : Finset ι) (E Y : ι → α → ℂ) (f : ℂ → ℂ) (w : α) :=
  ∑ i ∈ S, E i w * f (Y i w)

@[expose] public def family (μ : Measure α) (S : Finset ι) (E Y : ι → α → ℂ) (f : ℂ → ℂ) :=
  ∫ w, row S E Y f w ∂μ

@[expose] public def resolvent (b z : ℂ) := (b-z)⁻¹

public theorem ae_row (u : ∀ i ∈ S, Data μ (E i) (Y i) 4) :
    ∀ᵐ b : ℂ ∂volume, ∀ i ∈ S, Integrable (fun w ↦ E i w * resolvent b (Y i w)) μ :=
  (Finset.eventually_all _).mpr fun i e ↦ ae_pole (u i e)

public theorem family_full (u : ∀ i ∈ S, Data μ (E i) (Y i) 4) :
    Recovers (fun b ↦ family μ S E Y (resolvent b)) 4 (family μ S E Y axis) := by
  have b : family μ S E Y axis = ∑ i ∈ S, ∫ w, E i w * axis (Y i w) ∂μ :=
    integral_finsetSum _ (fun i e ↦ on_axis (u i e))
  rw [b]
  refine (Recovers.sum S (F:=fun i ↦ transform μ (E i) (Y i)) (fun i e ↦ full (u i e))).congr ?_
  filter_upwards [ae_row u] with z d
  exact (integral_finsetSum _ d).symm

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
