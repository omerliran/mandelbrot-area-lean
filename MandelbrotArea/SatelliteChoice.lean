module

public import MandelbrotArea.AllSatellites
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.OpenMapping

/-!
Attaching arbitrarily large satellites while avoiding a point

Use the angles 1/k approaching the previous root. The inverse
multiplier is locally one-to-one at the root of a satellite.
The next radius may be chosen after the new component is known.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc

@[expose] public def unitAngle (k : ℕ) := Complex.exp (2 * π * Complex.I / (k:ℂ))

public lemma unit_angles : Tendsto unitAngle atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ ↦ ((n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have r := (Complex.continuous_ofReal.tendsto _).comp t
  have v := (Complex.continuous_exp.tendsto _).comp (r.const_mul (2 * π * Complex.I))
  unfold unitAngle
  simpa [Function.comp_def,div_eq_mul_inv] using v

public structure Node where
  U : ↑components
  r : ℝ
  arc : RegularArc U 1 r

namespace Node

public theorem first : Nonempty Node := by
  let a : ↑centers := ⟨0,0,rfl⟩
  obtain ⟨V,_,_,h⟩ := all_satellites (componentOf a)
    (IsPrimitiveRoot.neg_one 0 (by decide) : IsPrimitiveRoot (-1:ℂ) 2) (by decide)
  obtain ⟨r,s⟩ := h.disks.2
  exact ⟨V,r,s⟩

variable (P : Node)

public lemma avoids (x : ℂ) :
    ∀ᶠ k in atTop, extended P.U (unitAngle k) ≠ x := by
  have t := at_circle P.U (norm_one (α:=ℂ)).le
  by_cases e : extended P.U 1 = x
  · subst x
    obtain ⟨g,_,b,u,_⟩ := scalar t rfl (norm_pos_iff.mp P.arc.regular)
    filter_upwards [unit_angles.eventually u,eventually_gt_atTop 1] with k l a y
    have z := Complex.isPrimitiveRoot_exp k (zero_lt_one.trans a).ne'
    exact z.ne_one a (l.symm.trans ((congrArg g y).trans b))
  · exact (t.continuousAt.tendsto.comp unit_angles).eventually (eventually_ne_nhds e)

@[expose] public def Next (L : ℕ) (x : ℂ) (Q : Node) : Prop :=
  (∃ k > L, Child P.U Q.U (unitAngle k) k ∧ dist (unitAngle k) 1 ≤ P.r/4) ∧
    reach Q.U Q.r < dist x (rootPoint Q.U)

public theorem next (L : ℕ) (x : ℂ) : ∃ Q, P.Next L x Q := by
  have t : 0 < P.r/4 := by linarith [P.arc.pos]
  obtain ⟨k,e,y,z,d⟩ := ((P.avoids x).and ((eventually_gt_atTop L).and
    ((eventually_gt_atTop 1).and (unit_angles.eventually (ball_mem_nhds _ t))))).exists
  obtain ⟨V,R,h,w⟩ := all_satellites P.U (Complex.isPrimitiveRoot_exp k
    (zero_lt_one.trans z).ne') z
  obtain ⟨r,s⟩ := w.disks.2
  have a : 0 < dist x (rootPoint V) := dist_pos.mpr (fun u ↦ e (w.root.trans u.symm))
  let v := dist x (rootPoint V)/(2*speed V 1)
  have b : 0 < v := div_pos a (mul_pos two_pos s.regular)
  refine ⟨⟨V,min r v,s.smaller (lt_min s.pos b) (min_le_left _ _)⟩,
    ⟨k,y,h,(mem_ball.mp d).le⟩,?_⟩
  change min r v * speed V 1 < dist x (rootPoint V)
  have l : v*(2*speed V 1) = dist x (rootPoint V) :=
    div_mul_cancel₀ _ (mul_pos two_pos s.regular).ne'
  linarith [mul_le_mul_of_nonneg_right (min_le_right r v) s.regular.le]

public lemma Next.step {P Q : Node} {L : ℕ} {x : ℂ} (h : P.Next L x Q) :
    Step P.U Q.U P.r := by
  obtain ⟨k,_,v,e⟩ := h.1
  obtain ⟨R,w⟩ := v.contact
  exact ⟨P.arc,unitAngle k,k,R,w,e⟩

end Node

end NeutralCycle

end
end MandelbrotArea.Periods
