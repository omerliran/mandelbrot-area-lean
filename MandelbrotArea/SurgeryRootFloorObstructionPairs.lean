module

public import MandelbrotArea.SurgeryRootFloorTimedLoss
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
# Selecting contacts by the distance between orbit values
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

/-- Cost of a contact of order k at j measured from the specified
terminal point. It depends on just the two indices. -/
@[expose] public def reachCost (c : ℂ) (n j k : ℕ) : ℝ :=
  max (dist (critical j c) (critical n c)) (dist (critical k c) (critical j c))

public lemma hit_separated (s : c ∉ attracting) (h : Hit c j k d g z) :
    0 < dist (critical k c) (critical j c) := by
  rw [h.radius]
  refine mul_pos h.chart.pos (norm_pos_iff.mpr ?_)
  rintro rfl
  have A := h.base.symm.trans h.reaches
  have m := h.prior
  have B := square_distance c (j-k-1)
  rw [show j-k-1+1 = j-k by omega,A,dist_self] at B
  exact (sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s (j-k-1)))).ne B

public lemma hit_width (s : c ∉ attracting) (n : ℕ)
    (h : Hit c j k d g z) :
    0 < reachCost c n j k ∧ dist (critical k c) (critical n c) ≤ 2*reachCost c n j k := by
  have l : dist (critical k c) (critical j c) ≤ reachCost c n j k := le_max_right ..
  have r : dist (critical j c) (critical n c) ≤ reachCost c n j k := le_max_left ..
  refine ⟨(hit_separated s h).trans_le l,?_⟩
  linarith only [l,r,dist_triangle (critical k c) (critical j c) (critical n c)]

/-- The predicate is finite in its two indices even though the
contact itself can be witnessed by arbitrary holomorphic branches. -/
@[expose] public def obstructionPairs (c : ℂ) (n t : ℕ) (R : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)) ×ˢ (Finset.range t)).filter fun ij ↦
    ‖dyn c ij.1‖ ≤ 8*‖dyn c n‖ ∧ dist (critical ij.1 c) (critical n c) ≤ R ∧
    ∃ d ≤ R, ∃ g z, Hit c ij.1 ij.2 d g z

end
end MandelbrotArea.Periods.Surgery.RootFloor
