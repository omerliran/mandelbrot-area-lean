module

public import MandelbrotArea.SurgeryRootFloorPassageSplit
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
# A connected pullback along a passage with one local exception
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

/-- The passage supplies a uniform modulus for the connected pullback.
Only the early orbit is restricted. -/
public theorem passage_pull (b : ℕ) (B : ℝ) (e : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ PassageSmall b B η τ := by
  induction b generalizing B η with
  | zero => exact ⟨1,one_pos,fun _ _ i ↦ by simp at i⟩
  | succ b ih =>
    obtain ⟨ρ,L,Q⟩ := connected_pull b one_pos le_rfl e
    let μ := min 1 (ρ/4)
    have v : 0 < μ := by unfold μ; positivity
    have u : μ ≤ 1 := min_le_left ..
    have m : 4*μ ≤ ρ := by linarith only [show μ ≤ ρ/4 from min_le_right ..]
    obtain ⟨τ,U,P⟩ := ih (2*(B+1)) (sq_pos_of_pos v)
    obtain ⟨δ,o,w,Y⟩ := passage_whole P U v u
    obtain ⟨σ,D,H⟩ := outer_uniform (b+1) B o w e
    obtain ⟨α,R,G⟩ := passage_split P U v u m
    refine ⟨min σ α,lt_min D R,?_⟩
    intro c n t r S s p I A J C E
    by_cases j : ∃ i : ℕ, t ≤ i ∧ i+t < n ∧ ‖critical i c‖ < μ*r
    · obtain ⟨i,z,l,q,g⟩ := last_middle j
      have W := G s p I A z l q g J C (E.mono Subset.rfl (ball_subset_ball
        (mul_le_mul_of_nonneg_right (min_le_right ..) p.le)))
      rw [Nat.succ_mul] at I
      exact Q s p (by omega) A.1
        (by linarith only [p,q,mul_le_of_le_one_left p.le u]) J C W
    push Not at j
    exact H s p A.1 I A.size (Y s p I A j) (by rw [dist_self]; positivity) J C
      (E.mono Subset.rfl (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left ..) p.le)))

public theorem passage_inverse (b : ℕ) (B : ℝ) (v : 0 < μ) (u : μ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ 16*δ ≤ 1 ∧
      ∀ {c : ℂ} {n t : ℕ} {r : ℝ}, c ∉ attracting → 0 < r →
      n+1 ≤ (b+1)*t → Passage c (critical n c) t r B →
      (∀ i : ℕ, t ≤ i → i+t < n → μ*r ≤ ‖critical i c‖) →
      Backward.Inverse c (critical n c) c n (δ*r) := by
  obtain ⟨_,p,P⟩ := passage_pull b (2*(B+1)) (sq_pos_of_pos v)
  exact passage_whole P p v u

end
end MandelbrotArea.Periods.Surgery.RootFloor
