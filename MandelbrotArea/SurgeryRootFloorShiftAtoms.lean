module

public import MandelbrotArea.SurgeryRootFloorPointPast
public import MandelbrotArea.SummableTransversality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The Cauchy transform on permuted orbits
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

/-- Cancellation of the pole at the critical value for any
permutation of countably many marked points. -/
public theorem shift_invariant (a : c ∈ M) (U : Inside c u)
    (S : HasSum b 0) (g : Equiv.Perm ℕ)
    (v : ∀ i, u (g i) = quad c (u i)) (w : ∀ i, b i = 2*u i*b (g i))
    (z : ℂ) (h : Esc c z) :
    transform u b z + transform u b (-z) = (2*z)^2 * transform u b (quad c z) := by
  have H := SummableOrbit.forward a h
  have t : Esc c (-z) := Esc.back (by simpa [quad] using H)
  have K := S.summable.norm
  have M := (terms U K h).hasSum.add (terms U K t).hasSum
  have I := g.hasSum_iff.mpr ((terms U K H).hasSum.sub (S.div_const (quad c z - c)))
  simp only [zero_div,sub_zero] at I
  apply M.unique
  refine (I.mul_left ((2*z)^2)).congr_fun ?_
  intro i
  have Q := U.ne H (g i)
  rw [v] at Q
  simp only [Function.comp_apply,v]
  exact SummableOrbit.step (w i) (U.ne h i) (U.ne t i) Q ((crit_inside a).ne H 0)

/-- Reindexing gives the same obstruction on one or several
two-sided orbits. It suffices for the selected atom to be visible
from the escaping set. -/
public theorem shift_atom {α : Type} (a : c ∈ M) (e : ℕ ≃ α)
    (U B : α → ℂ) (E : ∀ i k, ‖(quad c)^[k] (U i)‖ ≤ 2)
    (S : HasSum B 0) (g : Equiv.Perm α)
    (v : ∀ i, U (g i) = quad c (U i)) (w : ∀ i, B i = 2*U i*B (g i))
    (h : x ∈ closure {p | Esc c p}) :
    HasSum (fun i ↦ if U i = x then B i else 0) 0 := by
  have p : Inside c (U ∘ e) := fun i ↦ E (e i)
  have q := e.hasSum_iff.mpr S
  let f := (e.trans g).trans e.symm
  have H := shift_invariant a p q f (fun i ↦ by simp [f,v])
    (fun i ↦ by simpa [f] using w (e i))
  have D : Silent (U ∘ e) (B ∘ e) :=
    ⟨p.norm,q.summable,fun _ ↦ SummableOrbit.zero a p q.summable.norm H⟩
  exact e.hasSum_iff.mp (D.atom a p h)

end
end MandelbrotArea.Periods.Surgery.RootFloor
