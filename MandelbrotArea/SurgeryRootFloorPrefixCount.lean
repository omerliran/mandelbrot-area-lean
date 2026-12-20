module

public import MandelbrotArea.SurgeryRootFloorPrefixFailure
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
# Arbitrarily many failed visits within the initial block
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

public theorem prefix_count (a₀ : 1 ≤ C) (w₀ : ∀ m, Retreat C m)
    (b k : ℕ) (K : ℝ) (u : 0 < δ) (v : δ ≤ 1/4) :
    ∃ γ D : ℝ, 0 < γ ∧ γ ≤ δ ∧ 0 < D ∧
      ∀ {c y : ℂ} {t n : ℕ}, c ∉ attracting → 0 < ‖y‖ → n+1 ≤ b*t →
        (∀ i < t, ‖y‖ ≤ ‖critical i c‖) →
        ‖y‖*‖dyn c n‖ ≤ K → MissesScore c t n D →
        dist (critical n c) y ≤ γ*‖y‖ →
        ¬ Backward.Inverse c (critical n c) c n (γ*‖y‖) →
        k ≤ ((misses c y (δ*‖y‖) t).filter fun i ↦
          timed c i ≤ (C^k*516^b)*timed c n).card := by
  obtain ⟨μ,p,o,F⟩ := count_slow a₀ w₀ k 0 u (by linarith only [v])
  obtain ⟨γ,D,a,l,d,H⟩ := prefix_failure b K p (o.trans v)
  refine ⟨γ,D,a,l.trans o,d,?_⟩
  intro c y t n s r I h e M m B
  obtain ⟨i,g,_,w,u⟩ := H s r I h e M m B
  have A := F s r (t:=t) (by simpa using g)
    (fun j z ↦ h j (z.trans g)) u
  refine A.trans (Finset.card_le_card ?_)
  intro j y
  obtain ⟨q,Q⟩ := Finset.mem_filter.mp y
  refine Finset.mem_filter.mpr ⟨q,Q.trans ?_⟩
  rw [show (0:ℕ)+1=1 by rfl,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left w (pow_nonneg (zero_le_one.trans a₀) _)

end
end MandelbrotArea.Periods.Surgery.RootFloor
