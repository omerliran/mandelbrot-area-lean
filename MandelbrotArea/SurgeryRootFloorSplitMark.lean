module

public import MandelbrotArea.SurgeryRootFloorUniformMark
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
# Returning to the last small visit in the middle of an orbit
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

/-- The transfer for the part after the last small visit in the
middle. It transports an entire connected set. -/
public theorem split_mark (P : PullSmall b (h/2) (μ^2) τ)
    (hp : 0 < h) (U : 0 < τ) (v : 0 < μ) (V : μ ≤ 1) (L : 4*μ ≤ ρ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ {c : ℂ} {n t i : ℕ} {r : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < r → n+1 ≤ (b+1)*t →
      (∀ i < t, 4*r ≤ ‖critical i c‖) → ‖critical n c‖+h*r ≤ 3*r →
      t ≤ i → i+t < n → ‖critical i c‖ < μ*r →
      (∀ j : ℕ, i < j → j+t < n → μ*r ≤ ‖critical j c‖) →
      IsPreconnected S → c ∈ S →
      MapsTo ((quad c)^[n]) S (ball (critical n c) (σ*r)) →
      MapsTo ((quad c)^[i]) S (ball (critical i c) (ρ*r)) := by
  let δ := min (1/16) (min (h/2) (τ/2))
  have W : 0 < δ := by unfold δ; positivity
  have E : δ ≤ 1/16 := min_le_left ..
  have G : δ ≤ h/2 := (min_le_right ..).trans (min_le_left ..)
  have F : δ ≤ τ/2 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨σ,D,B⟩ := uniform_mark (b+1) W (by linarith only [E]) (sq_pos_of_pos v)
  refine ⟨σ,D,?_⟩
  intro c n t i r S s p I H a y m M Q J C A
  have Z := last_piece P s p v I H a y (show i < n by omega) Q W
    (by linarith only [G]) (by linarith only [F])
  let T := (quad c)^[i+1] '' S
  have N : IsPreconnected T :=
    J.image _ ((iterate_entire c (i+1)).continuousOn.mono (subset_univ _))
  have O : critical (i+1) c ∈ T := ⟨c,C,(critical_eq _ _).symm⟩
  have x : MapsTo ((quad c)^[n-(i+1)]) T (ball (critical n c) (σ*r)) := by
    rintro _ ⟨w,k,rfl⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : i+1 ≤ n)]
    exact A k
  have R : dist (critical (i+1) c) c ≤ r^2 := by
    rw [square_distance]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.le.trans (mul_le_of_le_one_left p.le V)) 2
  have K := B s p H (show n-(i+1)+1 ≤ (b+1)*t by omega)
    (by linarith only [a,mul_pos hp p]) Z R N O x
  intro z b₁
  apply mem_ball.mpr
  apply square_close (c:=c) v p L M.le
  have g := K ((quad c)^[i+1] z) ⟨z,b₁,rfl⟩
  rw [iterate_succ_apply',critical_eq,iterate_succ_apply',← critical_eq] at g
  exact g

end
end MandelbrotArea.Periods.Surgery.RootFloor
