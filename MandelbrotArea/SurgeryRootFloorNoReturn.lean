module

public import MandelbrotArea.SurgeryRootFloorNoIdentity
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
# Excluding near identity by continuation to zero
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

/-- Near identity would propagate to zero. A single exceptional value
in each small disk does not affect propagation. -/
public theorem no_return (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c y : ℂ} {r : ℝ} {t : ℕ}, 0 < r →
      Passage c y t r B → ¬WideFlat.Return c y (t+1) r ε := by
  let α : ℝ := 1/100000000
  have a : 0 < α := by unfold α; norm_num
  obtain ⟨m,g⟩ := Circuit.reach (2*B/α)
  obtain ⟨θ,v,_,w⟩ := WideFlat.around (show (0:ℝ) < 1 by norm_num)
    le_rfl a (by unfold α; norm_num) m (half_pos a)
  refine ⟨θ,v,?_⟩
  rintro c y r t p ⟨_,_,U,s,h,z,l⟩ ⟨k,e,f,d⟩
  have u := Real.sqrt_pos.mpr p
  have j : Circuit.linked U (α*(Real.sqrt r)^2) y m 0 := by
    apply g s h z (by positivity)
    intro x t₀
    rw [mem_closedBall,Real.sq_sqrt p.le,← mul_assoc,div_mul_cancel₀ _ a.ne']
    rw [dist_eq_norm]
    linarith only [(l x t₀).1,(l y h).1,norm_sub_le x y]
  apply no_identity (c:=c) p a e
  apply w u _ j
  · intro x t₀
    rw [Real.sq_sqrt p.le] at t₀ ⊢
    exact d _ (mem_closedBall.mpr (by unfold α at t₀; linarith only [mem_closedBall.mp t₀]))
  intro x t₀
  obtain ⟨b,W⟩ := (l _ t₀).2
  exact ⟨b,point_avoiding p W (by omega)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
