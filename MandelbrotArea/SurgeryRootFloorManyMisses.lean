module

public import MandelbrotArea.SurgeryRootFloorUnprotectedChain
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
# Unboundedly many failures in every early fraction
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


/-- Count only the earlier visits in the specified prefix whose
own inverse disk fails at the prescribed relative scale. -/
@[expose] public def misses (c y : ℂ) (R : ℝ) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (Unprotected c y R)

public theorem many_misses (k m : ℕ) (p : 0 < δ) (v : δ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {n t : ℕ},
      c ∉ attracting → 0 < ‖y‖ → n < 2^m*t →
      (∀ i < n, ‖y‖ ≤ ‖critical i c‖) → Unprotected c y (γ*‖y‖) n →
      k ≤ (misses c y (δ*‖y‖) t).card := by
  obtain ⟨γ,u,a,A⟩ := unprotected_chain k (m+1) p v
  refine ⟨γ,u,a,?_⟩
  intro c y n t s r I h f
  obtain ⟨F,x,g,j⟩ := A s r h f
  have b : 1 ≤ (2:ℕ)^m := one_le_pow₀ (by decide)
  have z : StrictAntiOn F (Iic k) := by
    apply strictAntiOn_Iic_of_succ_lt
    intro i l
    have w := (g (i+1) l).positive
    have q := j i l
    rw [pow_succ',mul_assoc] at q
    have D := Nat.le_mul_of_pos_left (F (i+1)) (zero_lt_one.trans_le b)
    change F (i+1) < F i
    omega
  let T := (Finset.range k).image (fun i ↦ F (i+1))
  have G : T.card = k := by
    unfold T
    rw [Finset.card_image_iff.mpr ?_,Finset.card_range]
    intro i l q d e
    exact Nat.succ.inj (z.injOn (Finset.mem_range.mp l : i+1 ≤ k)
      (Finset.mem_range.mp d : q+1 ≤ k) e)
  have E : T ⊆ misses c y (δ*‖y‖) t := by
    intro i o
    obtain ⟨i,w,rfl⟩ := Finset.mem_image.mp o
    have L : i < k := Finset.mem_range.mp w
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,g _ L⟩
    have q := j i L
    rw [pow_succ',mul_assoc] at q
    have D : F i ≤ F 0 := z.antitoneOn (mem_Iic.mpr (Nat.zero_le _))
      (mem_Iic.mpr L.le) (Nat.zero_le _)
    apply lt_of_not_ge
    intro l
    have w := Nat.mul_le_mul_left (2^m) l
    omega
  exact G.ge.trans (Finset.card_le_card E)

end
end MandelbrotArea.Periods.Surgery.RootFloor
