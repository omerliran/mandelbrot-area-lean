module

public import MandelbrotArea.SurgeryRootFloorPointLast
public import MandelbrotArea.SurgeryRootFloorPointGap
public import MandelbrotArea.SurgeryRootFloorBackward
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
# Reciprocal mass through the last visit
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

public lemma AtSample.shrink (H : AtSample c x m r) (e : R ≤ r) :
    AtSample c x m R :=
  ⟨fun u v i ↦ H.gap (u.trans e) (v.trans e) i,fun u ↦ H.copy (u.trans e)⟩

public lemma from_point_nn (c x : ℂ) (m : ℕ) : 0 ≤ from_point c x m :=
  Finset.sum_nonneg (fun _ _ ↦ by positivity)

/-- Control the mass of all visits, including the final incomplete block. -/
public theorem AtSample.complete (H : AtSample c x m r) (s : InfiniteReturns c)
    (p : 0 < r) (e : r ≤ 1)
    (a : ∀ i ∈ I, i ≤ n ∧ dist (critical i c) x ≤ r/2) :
    (∑ i ∈ I, ‖dyn c i‖⁻¹)*from_point c x m ≤
      18*weights c n + 64/r*from_point c x m := by
  have N := mul_nonneg (show 0 ≤ 64/r by positivity) (from_point_nn c x m)
  have P := weights_pos c n
  rcases I.eq_empty_or_nonempty with rfl|w
  · rw [Finset.sum_empty,zero_mul]
    linarith only [N,P]
  let j := I.max' w
  have l : j ∈ I := I.max'_mem w
  have b := (a j l).2
  have f := H.occupation (b.trans (half_le_self p.le)) (I:=I.erase j) (by
    intro i t
    obtain ⟨u,v⟩ := Finset.mem_erase.mp t
    exact ⟨lt_of_le_of_ne (Finset.le_max' _ _ v) u,(a i v).2.trans (half_le_self p.le)⟩)
  rw [← Finset.sum_erase_add _ _ l,add_mul]
  have G := weights_mono c (a j l).1
  rcases H.last s p e b with u|u
  · linarith only [P,G,f,mul_le_mul_of_nonneg_right u (from_point_nn c x m)]
  · linarith only [N,G,f,u]

end
end MandelbrotArea.Periods.Surgery.RootFloor
