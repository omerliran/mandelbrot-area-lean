module

public import MandelbrotArea.SurgeryRootFloorSegmentPacking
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
# Derivative mass in a protected block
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

/-- Only endpoints with derivative at most eight times the final
derivative need inverse segments. -/
@[expose] public def CappedSegments (c y : ℂ) (t n : ℕ) (R : ℝ) :=
  ∀ j ≤ n, ‖dyn c j‖ ≤ 8*‖dyn c n‖ → dist (critical j c) y ≤ R →
    ∀ i ≤ j, j-i ≤ t → Backward.Inverse c (critical j c) (critical i c) (j-i) R

public lemma CappedSegments.last (h : CappedSegments c y t n R)
    (e : dist (critical n c) y ≤ R) (o : i ≤ n) (b : n-i ≤ t) :
    Backward.Inverse c (critical n c) (critical i c) (n-i) R :=
  h n le_rfl (by linarith only [norm_nonneg (dyn c n)]) e i o b

public theorem capped_total (e : 0 < ε) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c y : ℂ} {n t : ℕ} {r R : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → 2000000000*R ≤ r →
      CappedSegments c y t n r → ¬ WideFlat.Return c y (t+1) r ε →
      dist (critical n c) y ≤ R →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧ dist (critical i c) (critical n c) ≤ R) →
      (∑ i ∈ I, ‖dyn c i‖) ≤ C*‖dyn c n‖ := by
  obtain ⟨N,v⟩ := pair_packing e
  refine ⟨8+16*N,le_add_of_nonneg_right (by positivity),?_⟩
  intro c y n t r R I s p L A f g q
  have X := no_short_of_out s n
  have G (i) (u : i ∈ I) : ‖dyn c i‖ ≤ 8*‖dyn c n‖ := by
    obtain ⟨a,b,d⟩ := q i u
    exact single_slope (A.last (by linarith only [p,L,g]) a b) s p a (by linarith only [p,L,d])
  have W := sum_from_bands (fun i ↦ ‖dyn c i‖) N
    (fun i a ↦ Backward.regular X _ (q _ a).1) ?_ (by positivity) G
  · linarith only [W,norm_nonneg (dyn c n)]
  intro J D z d H
  have E (i) (a : i ∈ J) : dist (critical i c) y ≤ r/1000000000 := by
    linarith only [L,g,(q i (z a)).2.2,dist_triangle (critical i c) (critical n c) y]
  refine v (n:=n) p d ?_ f E ?_ ?_
  · intro i a j m l
    exact A j (q j (z m)).1 (G j (z m)) (by linarith only [E j m,p]) i l
      ((Nat.sub_le_sub_right (q j (z m)).1 _).trans (q i (z a)).2.1)
  · intro i a
    obtain ⟨x,w⟩ := H i a
    exact ⟨x,by linarith only [w,d]⟩
  exact fun i a ↦ ⟨(q i (z a)).1,(q i (z a)).2.1⟩


public theorem segment_total (e : 0 < ε) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c y : ℂ} {n t : ℕ} {r R : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → 2000000000*R ≤ r →
      Segments c y t n r → ¬ WideFlat.Return c y (t+1) r ε →
      dist (critical n c) y ≤ R →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧ dist (critical i c) (critical n c) ≤ R) →
      (∑ i ∈ I, ‖dyn c i‖) ≤ C*‖dyn c n‖ := by
  obtain ⟨C,M,H⟩ := capped_total e
  refine ⟨C,M,?_⟩
  intro c y n t r R I s p l A f g q
  exact H s p l (fun _ j _ d _ o b ↦ A.back j d o b) f g q

end
end MandelbrotArea.Periods.Surgery.RootFloor
