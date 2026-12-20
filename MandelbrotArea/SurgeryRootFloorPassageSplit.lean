module

public import MandelbrotArea.SurgeryRootFloorPassagePieces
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
# Transferring through the last small visit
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

public theorem passage_split (P : PassageSmall b (2*(B+1)) (μ^2) τ)
    (U : 0 < τ) (v : 0 < μ) (V : μ ≤ 1) (L : 4*μ ≤ ρ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ {c : ℂ} {n t i : ℕ} {r : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < r → n+1 ≤ (b+1)*t →
      Passage c (critical n c) t r B →
      t ≤ i → i+t < n → ‖critical i c‖ < μ*r →
      (∀ j : ℕ, i < j → j+t < n → μ*r ≤ ‖critical j c‖) →
      IsPreconnected S → c ∈ S →
      MapsTo ((quad c)^[n]) S (ball (critical n c) (σ*r)) →
      MapsTo ((quad c)^[i]) S (ball (critical i c) (ρ*r)) := by
  let δ := min (1/16) (τ/4)
  have W : 0 < δ := by unfold δ; positivity
  have E : δ ≤ 1/16 := min_le_left ..
  have F : δ ≤ τ/4 := min_le_right ..
  obtain ⟨σ,D,G⟩ := outer_uniform (b+1) B W (by linarith only [E]) (sq_pos_of_pos v)
  refine ⟨σ,D,?_⟩
  intro c n t i r S s p I H y m M Q J C A
  have Z := passage_last P s p v I H y (show i < n by omega) Q W
    (by linarith only [E]) (by linarith only [F])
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
  have K := G s p H.1 (show n-(i+1)+1 ≤ (b+1)*t by omega)
    H.size Z R N O x
  intro z b₁
  apply mem_ball.mpr
  apply square_close (c:=c) v p L M.le
  have g := K ((quad c)^[i+1] z) ⟨z,b₁,rfl⟩
  rw [iterate_succ_apply',critical_eq,iterate_succ_apply',← critical_eq] at g
  exact g

end
end MandelbrotArea.Periods.Surgery.RootFloor
