module

public import MandelbrotArea.SurgeryRootFloorNoReturn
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
# Derivative sums over one terminal block in raw coordinates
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

public theorem passage_total (B : ℝ) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c : ℂ} {n t : ℕ} {r R : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → 1000000000*R ≤ r → Passage c (critical n c) t r B →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧ dist (critical i c) (critical n c) ≤ R) →
      (∑ i ∈ I, ‖dyn c i‖) ≤ C*‖dyn c n‖ := by
  obtain ⟨ε,e,h⟩ := no_return B
  obtain ⟨N,v⟩ := WideFlat.packed e
  refine ⟨8+16*N,le_add_of_nonneg_right (by positivity),?_⟩
  intro c n t r R I s p L A q
  have X := no_short_of_out s n
  have g (i : ℕ) (l : i < t) : r ≤ dist (critical i c) (critical n c) :=
    by linarith only [A.2.1 i l,p]
  have G (i) (u : i ∈ I) : ‖dyn c i‖ ≤ 8 * ‖dyn c n‖ := by
    obtain ⟨a,b,d⟩ := q i u
    rcases a.eq_or_lt with z|z
    · subst i
      linarith only [norm_nonneg (dyn c n)]
    have k := segment_bound X z p (fun j y ↦ g _ (y.trans_le b))
      (show (0:ℝ) < 1 by norm_num) le_rfl
    apply le_of_mul_le_mul_left _ p
    have Y : dist (critical i c) (critical n c) ≤ r := by linarith only [p,L,d]
    linarith only [k,mul_le_mul_of_nonneg_right Y (norm_nonneg (dyn c n))]
  have W := sum_from_bands (fun i ↦ ‖dyn c i‖) N
    (fun i a ↦ Backward.regular X _ (q _ a).1) ?_ (by positivity) G
  · linarith only [W,norm_nonneg (dyn c n)]
  intro J D y d H
  apply v p d (fun i b ↦ g _ (by omega)) (h p A)
  · intro i a
    linarith only [L,(q i (y a)).2.2]
  · intro i a
    obtain ⟨t₀,t₁⟩ := H i a
    exact ⟨t₀,by linarith only [t₁,d]⟩
  intro i a j b
  have u := (q _ (y a)).2.1
  have l := (q _ (y b)).1
  omega

end
end MandelbrotArea.Periods.Surgery.RootFloor
