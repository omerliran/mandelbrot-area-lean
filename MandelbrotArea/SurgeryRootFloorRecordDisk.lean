module

public import MandelbrotArea.SurgeryRootFloorCubicChain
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
# Control up to the nearest dynamical root at a weighted derivative record
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


/-- A fixed proportional gap to all earlier preimages extends the
weighted record estimate to the closed disk, including the nearest new root.
Only the smaller initial disk is required to be injective. -/
public theorem record_disk (k : 1 ≤ K) (t : 1 ≤ T) (p : 0 < η) (e : η ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ} {d : ℝ}, c ∉ attracting → WeightedLow c K (n+1) →
      0 < d → (∀ x ∈ zeros c n, d ≤ dist x c) →
      (∀ i < n, ∀ x, (quad c)^[i] x = 0 → (T+η)*d ≤ dist x c) →
      ∀ z ∈ closedBall c (T*d),
        Growth.Control (deviation c n) z (η/2*d) (d*‖dyn c n‖) B := by
  obtain ⟨ι,q,_,H⟩ := clear_nearby le_rfl (show 1 ≤ 100*K by linarith only [k])
  have u : η/2 ≤ 1 := by linarith only [e]
  obtain ⟨A,a,F⟩ := weighted_uniform (by linarith only [t] : 1 ≤ T+1)
    (half_pos p) u q k
  obtain ⟨B,b,J⟩ := cubic_chain T (half_pos p) a
  refine ⟨B,(large_one a).trans b,?_⟩
  intro c n d s l o m g z Z
  have N := no_short_of_out s (n+1)
  have D := H N (l.nearby N k) o (fun x X ↦ (m x X).trans_eq (one_mul _).symm)
  have V : closedBall c (T*d) ⊆ Tube c {y | Earlier c n y} T η d := by
    intro w W
    refine ⟨mem_closedBall.mp W,?_⟩
    rintro x ⟨i,I,Q⟩
    linarith only [g i I x Q,dist_triangle_left x c w,mem_closedBall.mp W,dist_comm w x,
      dist_comm c w]
  have U := norm_pos_iff.mpr (N.weaken (Nat.le_succ n)).nonzero
  have P := one_pos.trans_le t
  refine J (Growth.regular _ _) (mul_pos o U) o (S:=closedBall c (T*d))
    (fun _ x ↦ mem_closedBall.mp x)
    (Growth.Crossing.convex (convex_closedBall _ _) (Subset.rfl)
      (mul_pos Growth.step_pos (mul_pos (half_pos p) o))
      (mem_closedBall_self (mul_pos P o).le) Z)
    (Growth.initial o u (large_one a)) ?_
  exact fun _ w _ y ↦ F N o D l (expand_tube o e (V w) y)

end
end MandelbrotArea.Periods.Surgery.RootFloor
