module

public import MandelbrotArea.SurgeryRootFloorSplitMark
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
# Connected pullbacks over arbitrarily many fixed blocks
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

/-- Uniform shrinkage at the critical value over any fixed number
of time blocks. There are no restrictions on the middle or late
visits and no derivative or backward separation hypotheses. -/
public theorem connected_pull (b : ℕ) (hp : 0 < h) (hv : h ≤ 1) (e : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ PullSmall b h η τ := by
  induction b generalizing h η with
  | zero =>
    exact ⟨1,one_pos,fun _ _ i ↦ by simp at i⟩
  | succ b ih =>
    obtain ⟨ρ,L,Q⟩ := ih hp hv e
    let μ := min 1 (ρ/4)
    have v : 0 < μ := by unfold μ; positivity
    have u : μ ≤ 1 := min_le_left ..
    have m : 4*μ ≤ ρ := by linarith only [show μ ≤ ρ/4 from min_le_right ..]
    obtain ⟨τ,U,P⟩ := ih (half_pos hp) (by linarith only [hv]) (sq_pos_of_pos v)
    obtain ⟨δ,o,w,Y⟩ := whole_piece P hp U v u
    obtain ⟨σ,D,B⟩ := uniform_mark (b+1) o w e
    obtain ⟨α,R,G⟩ := split_mark P hp U v u m
    refine ⟨min σ α,lt_min D R,?_⟩
    intro c n t r S s p I H A J C E
    by_cases j : ∃ i : ℕ, t ≤ i ∧ i+t < n ∧ ‖critical i c‖ < μ*r
    · obtain ⟨i,z,l,q,g⟩ := last_middle j
      have W := G s p I H A z l q g J C (E.mono Subset.rfl (ball_subset_ball
        (mul_le_mul_of_nonneg_right (min_le_right ..) p.le)))
      rw [Nat.succ_mul] at I
      have d : ‖critical i c‖+h*r ≤ 3*r := by
        linarith only [p,q,mul_le_of_le_one_left p.le hv,mul_le_of_le_one_left p.le u]
      exact Q s p (by omega) H d J C W
    push Not at j
    exact B s p H I (by linarith only [A,mul_pos hp p]) (Y s p I H A j)
      (by rw [dist_self]; positivity) J C (E.mono Subset.rfl (ball_subset_ball
        (mul_le_mul_of_nonneg_right (min_le_left ..) p.le)))

public theorem connected_half_scale (b : ℕ) (e : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {n t : ℕ} {S : Set ℂ},
      c ∉ attracting → n+1 ≤ b*t →
      (∀ i < t, 2*‖critical n c‖ ≤ ‖critical i c‖) →
      IsPreconnected S → c ∈ S →
      MapsTo ((quad c)^[n]) S (ball (critical n c) (δ*‖critical n c‖)) →
      ∀ x ∈ S, dist x c < η*‖critical n c‖^2 := by
  obtain ⟨τ,p,P⟩ := connected_pull b one_pos le_rfl (mul_pos (by norm_num : (0:ℝ)<4) e)
  refine ⟨τ/2,half_pos p,?_⟩
  intro c n t S s I H J C E x X
  have o := norm_pos_iff.mpr (LocalSize.no_zero s n)
  rw [div_mul_eq_mul_div,mul_div_assoc] at E
  have q := P s (half_pos o) I (fun i t ↦ by linarith only [H _ t])
    (by linarith) J C E x X
  linarith only [q]

end
end MandelbrotArea.Periods.Surgery.RootFloor
