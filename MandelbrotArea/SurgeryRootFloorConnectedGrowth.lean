module

public import MandelbrotArea.SurgeryRootFloorDiskProtection
public import MandelbrotArea.SurgeryRootFloorTimedCount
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
# The size of a connected set on a selected inverse branch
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

/-- A connected set containing a marked point stays on its inverse
branch as long as the image remains inside a concentric subdisk. -/
public lemma small_branch (F : Expansion.Pullback c y n R f)
    (u : α < 1) (a : IsPreconnected S) (e : MapsTo ((quad c)^[n]) S (ball y (R*α)))
    (b : f 0 ∈ S) : S ⊆ f '' ball 0 α := by
  have k : closedBall (0:ℂ) α ⊆ Renorm.disk := closedBall_subset_ball u
  have o : IsOpen (f '' ball 0 α) := (DiskMap.of_bij F.ana
    ⟨mapsTo_image _ _,F.inj,surjOn_image _ _⟩).openImage _ isOpen_ball (ball_subset_ball u.le)
  have v : closure (f '' ball 0 α) ⊆ f '' closedBall 0 α :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn (F.ana.continuousOn.mono k)).isClosed
  have z (x : ℂ) (j : x ∈ S) (t : x ∈ f '' Renorm.disk) : x ∈ f '' ball 0 α := by
    obtain ⟨w,d,rfl⟩ := t
    have A := mem_ball.mp (e j)
    rw [F.solves _ d,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg F.pos.le] at A
    exact ⟨w,mem_ball_zero_iff.mpr (lt_of_mul_lt_mul_left A F.pos.le),rfl⟩
  exact a.subset_of_closure_inter_subset o
    ⟨_,b,z _ b ⟨0,Charts.center_mem,rfl⟩⟩ (fun _ t ↦ z _ t.2 (image_mono k (v t.1)))

public lemma connected_growth (F : Expansion.Pullback c y n R f)
    (u : α ≤ 1/2) (a : IsPreconnected S) (e : MapsTo ((quad c)^[n]) S (ball y (R*α)))
    (b : f 0 ∈ S) (m : x ∈ S) : dist x (f 0) < 4*‖deriv f 0‖*α := by
  obtain ⟨z,o,rfl⟩ := small_branch F (by linarith only [u]) a e b m
  have j := mem_ball_zero_iff.mp o
  have v := pos_of_mul_pos_right ((F.slope Charts.center_mem).symm ▸ F.pos)
    (norm_nonneg _)
  exact (half_growth F (j.le.trans u)).trans_lt (mul_lt_mul_of_pos_left j (by positivity))

end
end MandelbrotArea.Periods.Surgery.RootFloor
