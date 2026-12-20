module

public import MandelbrotArea.SurgeryRootFloorObstructionPairs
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
# A small contact with a contact-free inner disk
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

public lemma pair_membership :
    (j,k) ∈ obstructionPairs c n t R ↔ j ≤ n ∧ k < t ∧
    ‖dyn c j‖ ≤ 8*‖dyn c n‖ ∧ dist (critical j c) (critical n c) ≤ R ∧
    ∃ d ≤ R, ∃ g z, Hit c j k d g z := by
  simp only [obstructionPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
    Nat.lt_succ_iff,and_assoc]

public theorem first_pair (s : c ∉ attracting)
    (f : ¬ CappedFree c (critical n c) t n R) :
    ∃ j k, (j,k) ∈ obstructionPairs c n t R ∧
      CappedFree c (critical n c) t n (reachCost c n j k / 2) := by
  have M : (obstructionPairs c n t R).Nonempty := by
    by_contra q
    apply f
    intro j k d g z l b m o e H
    exact q ⟨(j,k),pair_membership.mpr ⟨l,o,b,m,d,e,g,z,H⟩⟩
  obtain ⟨⟨j,k⟩,u,v⟩ := Finset.exists_min_image _
    (fun x : ℕ × ℕ ↦ reachCost c n x.1 x.2) M
  obtain ⟨_,_,_,a,d,b,g,z,H⟩ := pair_membership.mp u
  have F : reachCost c n j k ≤ R := max_le a (H.interior.le.trans b)
  have L := (hit_width s n H).1
  have P := (half_lt_self L).trans_le F
  refine ⟨j,k,u,?_⟩
  intro i l x G w A Z e t y B
  have V := v (i,l) (pair_membership.mpr ⟨A,t,Z,e.trans P.le,x,y.trans P.le,G,w,B⟩)
  exact (half_lt_self L).not_ge (V.trans (max_le e (B.interior.le.trans y)))

end
end MandelbrotArea.Periods.Surgery.RootFloor
