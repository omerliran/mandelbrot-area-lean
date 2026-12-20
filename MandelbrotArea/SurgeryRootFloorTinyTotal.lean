module

public import MandelbrotArea.SurgeryRootFloorMarkedSize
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
# Expansion between small landings in a single block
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

/-- Inside a small disk each landing expands by at least two from
any other landing at most one block earlier. -/
public lemma tiny_expand (p : 0 < r)
    (H : ∀ i < t, 4*r ≤ ‖critical i c‖)
    (l : i < j) (u : j-i ≤ t) (a : 4*‖critical i c‖ ≤ r)
    (d : 4*‖critical j c‖ ≤ r) : 2*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  have V : (quad c)^[j-i] (critical i c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,critical_eq]
  have G (k) (h : k < j-i) : 2*r ≤ dist (critical k c) (critical j c) := by
    rw [dist_eq_norm]
    linarith only [H k (h.trans_le u),p,d,norm_le_norm_sub_add (critical k c) (critical j c)]
  have B : Backward.Inverse c (critical j c) (critical i c) (j-i) (2*r) :=
    land (by positivity) V G
  have Z := B.slope (Nat.sub_pos_of_lt l)
  have T : 2 ≤ ‖mulAt c (critical i c) (j-i)‖ := by
    apply le_of_mul_le_mul_left _ p
    linarith only [Z,mul_le_mul_of_nonneg_right a (norm_nonneg (mulAt c (critical i c) (j-i)))]
  have D := dyn_add c i (j-i)
  rw [Nat.sub_add_cancel l.le,(state _ _ _).2.deriv] at D
  change dyn c j = mulAt c (critical i c) (j-i) * dyn c i at D
  rw [D,norm_mul]
  exact mul_le_mul_of_nonneg_right T (norm_nonneg _)

public lemma tiny_total (p : 0 < r)
    (H : ∀ i < t, 4*r ≤ ‖critical i c‖) (d : 4*‖critical n c‖ ≤ r)
    (h : ∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧ 4*‖critical i c‖ ≤ r) :
    (∑ i ∈ I, ‖dyn c i‖) ≤ 2*‖dyn c n‖ := by
  induction I using Finset.strongInductionOn generalizing n with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e|g
    · rw [e,Finset.sum_empty]
      positivity
    obtain ⟨j,o,B⟩ := I.exists_max_image id g
    obtain ⟨y,u,v⟩ := h j o
    have M : ‖dyn c j‖ ≤ ‖dyn c n‖ := by
      rcases y.eq_or_lt with e|e
      · rw [e]
      linarith only [tiny_expand p H e u v d,norm_nonneg (dyn c j)]
    rw [← Finset.sum_erase_add _ _ o]
    suffices A : (∑ i ∈ I.erase j, ‖dyn c i‖) ≤ ‖dyn c j‖ by linarith only [A,M]
    rcases (I.erase j).eq_empty_or_nonempty with e|f
    · rw [e,Finset.sum_empty]
      positivity
    obtain ⟨k,b,w⟩ := (I.erase j).exists_max_image id f
    obtain ⟨z,q⟩ := Finset.mem_erase.mp b
    obtain ⟨_,m,t₀⟩ := h _ q
    have k₀ : k < j := lt_of_le_of_ne (B k q) z
    apply le_trans _ (tiny_expand p H k₀ (by omega) t₀ v)
    apply ih _ (Finset.erase_ssubset o) t₀
    intro i l
    obtain ⟨_,e,F⟩ := h _ (Finset.mem_erase.mp l).2
    exact ⟨w _ l,by omega,F⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
