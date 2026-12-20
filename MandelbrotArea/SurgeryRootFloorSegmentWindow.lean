module

public import MandelbrotArea.SurgeryRootFloorProtected
public import MandelbrotArea.SurgeryRootFloorRadialNoReturn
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
# Comparing visits along available inverse branches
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

/-- Only the specific segment being compared is needed. -/
public lemma single_window (h : Backward.Inverse c (critical j c) (critical i c) (j-i) R) (p : 0 < R) (a : 0 < D)
    (u : D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ 16*D)
    (v : D ≤ ‖dyn c j‖ ∧ ‖dyn c j‖ ≤ 16*D)
    (e : dist (critical j c) y ≤ R/1000000000)
    (l : i ≤ j) :
    WideFlat.Window c (critical i c) y (j-i) R := by
  have f : (quad c)^[j-i] (critical i c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  have d := congrArg norm (dyn_add c i (j-i))
  rw [Nat.sub_add_cancel l,norm_mul] at d
  have r := a.trans_le u.1
  refine ⟨p,f.symm ▸ e,?_,?_,?_⟩
  · rw [f]
    exact inverse_reduce h (half_pos p) (by linarith)
  · apply le_of_mul_le_mul_right _ r
    linarith only [d,v.1,u.2]
  apply le_of_mul_le_mul_right _ r
  linarith only [d,u.1,v.2]

public lemma Segments.window (h : Segments c y t n R) (p : 0 < R) (a : 0 < D)
    (u : D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ 16*D)
    (v : D ≤ ‖dyn c j‖ ∧ ‖dyn c j‖ ≤ 16*D)
    (e : dist (critical j c) y ≤ R/1000000000)
    (l : i ≤ j) (s : j-i ≤ t) (w : j ≤ n) :
    WideFlat.Window c (critical i c) y (j-i) R := by
  exact single_window (h.back w (by linarith only [e,p]) l s) p a u v e l

public lemma single_slope (h : Backward.Inverse c (critical n c) (critical i c) (n-i) R)
    (s : c ∉ attracting) (p : 0 < R)
    (l : i ≤ n) (o : dist (critical i c) (critical n c) ≤ R) :
    ‖dyn c i‖ ≤ 8*‖dyn c n‖ := by
  obtain ⟨g,Z,Q⟩ := h
  have f := Visits.radius_le (no_short_of_out s n _ (Nat.sub_le _ _)) Z one_pos le_rfl
  have j := Z.slope Charts.center_mem
  rw [Q] at f j
  have x : ‖deriv g 0‖ ≤ 8*R := by linarith only [o,f]
  rw [chain_rule l,norm_mul,← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  apply le_of_mul_le_mul_right _ p
  linarith only [j,mul_le_mul_of_nonneg_left x (norm_nonneg (mulAt c (critical i c) (n-i)))]


public lemma Segments.slope (h : Segments c y t n R)
    (s : c ∉ attracting) (p : 0 < R) (e : dist (critical n c) y ≤ R)
    (l : i ≤ n) (b : n-i ≤ t) (o : dist (critical i c) (critical n c) ≤ R) :
    ‖dyn c i‖ ≤ 8*‖dyn c n‖ := by
  exact single_slope (h.back le_rfl e l b) s p l o

end
end MandelbrotArea.Periods.Surgery.RootFloor
