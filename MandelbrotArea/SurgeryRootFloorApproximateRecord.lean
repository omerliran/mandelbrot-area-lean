module

public import MandelbrotArea.SurgeryRootFloorManyMisses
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
# Unboundedly many failed earlier visits at approximate minima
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


/-- Earlier visits close to the terminal value which also lack an
inverse at a fixed fraction of their own modulus. -/
@[expose] public def failedVisits (c : ℂ) (n t : ℕ) (η : ℝ) : Finset ℕ :=
  (Finset.range t).filter fun i ↦ dist (critical i c) (critical n c) < η*‖critical n c‖ ∧
    ¬ Backward.Inverse c (critical i c) c i (η*‖critical i c‖)

/-- The comparison with the previous minimum permits a small
relative shortfall. -/
public theorem approximate_record (k m : ℕ) (p : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ ∀ {c : ℂ} {n t : ℕ},
      c ∉ attracting → n < 2^m*t → t ≤ n →
      (∀ i < n, (1-γ)*‖critical n c‖ ≤ ‖critical i c‖) →
      ¬ Backward.Inverse c (critical n c) c n (γ*‖critical n c‖) →
      k ≤ (failedVisits c n t η).card := by
  let δ := min (η/2) 1
  have v : 0 < δ := by unfold δ; positivity
  have d : δ ≤ η/2 := min_le_left ..
  obtain ⟨α,a,u,H⟩ := many_misses k m v (min_le_right ..)
  let γ := α/4
  have e : α ≤ 1 := u.trans (min_le_right ..)
  have b : 0 < γ := by unfold γ; positivity
  have w : γ ≤ 1/4 := by unfold γ; linarith only [e]
  refine ⟨γ,b,w,?_⟩
  intro c n t s I J h f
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
  have A (i) (l : i < n) : ‖y‖ ≤ ‖critical i c‖ := Y.trans_le (h i l)
  have F : Unprotected c y (α*‖y‖) n :=
    ⟨L.trans_lt G,fun q ↦ f (inverse_reduce q o G.le)⟩
  refine (H s z I A F).trans (Finset.card_le_card ?_)
  intro i l
  obtain ⟨g,q⟩ := Finset.mem_filter.mp l
  have M := A i ((Finset.mem_range.mp g).trans_le J)
  have U : ‖y‖ ≤ ‖critical n c‖ := by linarith only [Y,o]
  refine Finset.mem_filter.mpr ⟨g,?_,?_⟩
  · linarith only [q.1,L,dist_triangle_right (critical i c) (critical n c) y,
      mul_le_mul_of_nonneg_left U v.le,mul_le_mul_of_nonneg_right d r.le,
      mul_le_mul_of_nonneg_right u z.le,G]
  exact (q.mono ((mul_le_mul_of_nonneg_left M v.le).trans
    (mul_le_mul_of_nonneg_right (by linarith only [d,p]) (norm_nonneg _)))).2

end
end MandelbrotArea.Periods.Surgery.RootFloor
