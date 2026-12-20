module

public import MandelbrotArea.SurgeryRootFloorPrefixCount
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
# Approximate minima measured only against the initial block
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

/-- At an approximate minimum relative to just the initial block,
test only prior failed inverses in that block. -/
public theorem prefix_record (a₀ : 1 ≤ C) (w₀ : ∀ m, Retreat C m)
    (q k : ℕ) (K : ℝ) (p : 0 < η) :
    ∃ γ D : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ},
      c ∉ attracting → n+1 ≤ q*t →
      (∀ i < t, (1-γ)*‖critical n c‖ ≤ ‖critical i c‖) →
      ‖dyn c (n+1)‖ ≤ K → MissesScore c t n D →
      ¬ Backward.Inverse c (critical n c) c n (γ*‖critical n c‖) →
      k ≤ (slowFailures c n t η (C^k*516^q)).card := by
  let δ := min (η/2) (1/4)
  have v : 0 < δ := by unfold δ; positivity
  have d : δ ≤ η/2 := min_le_left ..
  obtain ⟨α,D,a,u,d₀,H⟩ := prefix_count a₀ w₀ q k K v (min_le_right ..)
  let γ := α/4
  have e : α ≤ 1 := u.trans ((min_le_right ..).trans (by norm_num))
  have b : 0 < γ := by unfold γ; positivity
  have w : γ ≤ 1/4 := by unfold γ; linarith only [e]
  refine ⟨γ,D,b,w,d₀,?_⟩
  intro c n t s I h e₁ W f
  let y := (1-γ) • critical n c
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have B : 0 < 1-γ := by linarith only [w]
  have Y : ‖y‖ = (1-γ)*‖critical n c‖ := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg B.le]
  have L : dist (critical n c) y = γ*‖critical n c‖ := by
    rw [dist_eq_norm,show critical n c-y = γ • critical n c by
      unfold y; rw [sub_smul,one_smul,sub_sub_cancel]]
    rw [norm_smul,Real.norm_of_nonneg b.le]
  have o := mul_pos b r
  have G : γ*‖critical n c‖ < α*‖y‖ := by
    rw [Y,← mul_assoc]
    apply mul_lt_mul_of_pos_right _ r
    linarith only [show γ = α/4 from rfl,a,mul_le_mul_of_nonneg_left w a.le]
  have z : 0 < ‖y‖ := Y.symm ▸ mul_pos B r
  have A (i) (l : i < t) : ‖y‖ ≤ ‖critical i c‖ := Y.trans_le (h i l)
  have F : Unprotected c y (α*‖y‖) n :=
    ⟨L.trans_lt G,fun q ↦ f (inverse_reduce q o G.le)⟩
  have U : ‖y‖ ≤ ‖critical n c‖ := by linarith only [Y,o]
  have P : ‖y‖*‖dyn c n‖ ≤ K := by
    rw [Rescaling.critical_step] at e₁
    linarith only [e₁,mul_le_mul_of_nonneg_right U (norm_nonneg (dyn c n)),
      mul_nonneg r.le (norm_nonneg (dyn c n))]
  refine (H s z I A P W F.1.le F.2).trans (Finset.card_le_card ?_)
  intro i l
  obtain ⟨l₁,j⟩ := Finset.mem_filter.mp l
  obtain ⟨g,q⟩ := Finset.mem_filter.mp l₁
  have M := A i (Finset.mem_range.mp g)
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨g,?_,?_⟩,j⟩
  · linarith only [q.1,L,dist_triangle_right (critical i c) (critical n c) y,
      mul_le_mul_of_nonneg_left U v.le,mul_le_mul_of_nonneg_right d r.le,
      mul_le_mul_of_nonneg_right u z.le,G]
  exact (q.mono ((mul_le_mul_of_nonneg_left M v.le).trans
    (mul_le_mul_of_nonneg_right (by linarith only [d,p]) (norm_nonneg _)))).2

end
end MandelbrotArea.Periods.Surgery.RootFloor
