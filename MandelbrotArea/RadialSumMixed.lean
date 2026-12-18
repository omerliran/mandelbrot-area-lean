module

public import MandelbrotArea.RadialSumPolarization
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
# A finite Lauricella expression for every mixed inner product of rotated charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open Lauricella

public theorem combined_bound (U V : ↑components) (h : Angle a) (g : Angle b) (n : ℕ) :
    ‖taylor (rotate U a + rotate V b) n‖ ≤ 6 := by
  rw [taylor_add (rotate_center U a) (rotate_center V b),rotate_taylor,rotate_taylor]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,h.unit,g.unit,one_pow,one_mul,one_mul]
  linarith only [Spectrum.two U n,Spectrum.two V n]

public theorem combined_constant (U V : ↑components) (h : Angle a) (g : Angle b) :
    ((‖line U h + line V g‖^2 : ℝ) : ℂ) ∈ constants := by
  let R := min (1+Collar.width U) (1+Collar.width V)
  have p : 1 < R := lt_min (lt_add_of_pos_right _ (Collar.spec U).pos)
    (lt_add_of_pos_right _ (Collar.spec V).pos)
  let f := rotate U a + rotate V b
  have e : AnalyticOnNhd ℂ f (closedBall 0 R) :=
    (rotated_analytic U h (min_le_left _ _)).add (rotated_analytic V g (min_le_right _ _))
  have l : AnalyticOnNhd ℂ f Lauricella.unit :=
    e.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall p.le))
  have m : ∀ z ∈ Lauricella.unit, IsAlgebraic (Base z) (f z) :=
    fun _ t ↦ (rotated_both U h t).1.add (rotated_both V g t).1
  have d : ∀ z ∈ Lauricella.unit, IsAlgebraic (Base z) (Lauricella.reflect f z) := by
    intro z t
    rw [Lauricella.reflect,show f = _ + _ from rfl,Pi.add_apply,map_add]
    exact (rotated_both U h t).2.add (rotated_both V g t).2
  obtain ⟨r,u,v,s⟩ := regular_integral l (integrand_analytic l) m d p
  rw [integral_energy u (e.mono (closedBall_subset_closedBall v.le))
    (combined_bound U V h g) (combined U V h g)] at s
  have k : (2:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have j := of_alg (K.inv_mem (K.mul_mem (show (2:ℂ) ∈ K by norm_num) I_mem))
  simpa only [inv_mul_cancel_left₀ k] using constants.mul_mem j s

public theorem mixed_constant (U V : ↑components) (h : Angle a) (g : Angle b) :
    (inner ℝ (line U h) (line V g) : ℂ) ∈ constants := by
  have e : ((‖line U h + line V g‖^2 : ℝ) : ℂ) ∈ constants := combined_constant U V h g
  have t : (inner ℝ (line U h) (line V g) : ℂ) =
      (2:ℂ)⁻¹ * (((‖line U h + line V g‖^2 : ℝ) : ℂ) -
        (volume.real U.val : ℂ) - (volume.real V.val : ℂ)) := by
    rw [norm_add_sq_real,line_norm,line_norm]
    push_cast
    ring
  rw [t]
  exact constants.mul_mem (of_alg (K.inv_mem (by norm_num)))
    (constants.sub_mem (constants.sub_mem e (Lauricella.component U)) (Lauricella.component V))

public theorem mixed_formula (U V : ↑components) (h : Angle a) (g : Angle b) :
    ∃ E : Formula, E.eval = (inner ℝ (line U h) (line V g) : ℂ) :=
  finite_formula (mixed_constant U V h g)

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
