module

public import MandelbrotArea.SurgeryRootFloorPassage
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
# The even iterate obstruction along a passage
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

public lemma point_avoiding (p : 0 < r)
    (h : ∀ i < t, critical i c = w ∨ r ≤ dist (critical i c) y)
    (j : k ≤ t) : Avoiding c y w k (Real.sqrt r) 1 := by
  intro z R a e b d
  apply land e rfl
  intro i l
  rcases h i (l.trans_le j) with q|q
  · rw [q]
    exact d
  have u := a.value
  rw [Real.sq_sqrt p.le] at u b
  linarith only [b,q,u,p,dist_triangle (critical i c) ((quad c)^[k] z) y]

/-- An iterate is even, and so cannot approximate the identity
on a disk about the critical point. -/
public lemma no_identity (p : 0 < r) (v : 0 < α) (o : 0 < k) :
    ¬Extension.Disk c 0 k (Real.sqrt r) α (α/2) := by
  intro h
  let u : ℂ := ↑(α*r)
  have d : ‖u‖ = α*r := by
    unfold u
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have a := h u (by rw [mem_closedBall_zero_iff,d,Real.sq_sqrt p.le])
  have b := h (-u) (by rw [mem_closedBall_zero_iff,norm_neg,d,Real.sq_sqrt p.le])
  have t : (quad c)^[k] (-u) = (quad c)^[k] u := by
    cases k with
    | zero => omega
    | succ k =>
      rw [iterate_succ_apply,iterate_succ_apply,show quad c (-u) = quad c u by
        unfold quad; ring]
  rw [t,Real.sq_sqrt p.le] at b
  rw [dist_comm,Real.sq_sqrt p.le] at a
  have e : dist u (-u) = 2*(α*r) := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_two,d]
  linarith only [mul_pos v p,e,a,b,dist_triangle u ((quad c)^[k] u) (-u)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
