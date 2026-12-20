module

public import MandelbrotArea.SurgeryRootFloorPrevents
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
# Moving back with controlled derivative when no component has been found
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

public lemma Prevents.segments (H : Prevents c y n (8*K) δ α)
    (p : 0 < α) (a : α ≤ δ/2) (r : 0 < ‖y‖)
    (k : ‖y‖*‖dyn c n‖ ≤ K) (F : Protected c y t (δ*‖y‖)) :
    CappedSegments c y t n (α*‖y‖) := by
  intro j l A e i o b
  by_contra q
  obtain ⟨m,B,g,z,G⟩ := ContactsAtScale.first (c:=c) (mul_pos p r)
    (Nat.sub_le j i) (by rwa [Nat.sub_sub_self o])
  have L : ‖y‖*‖dyn c j‖ ≤ 8*K := by
    linarith only [k,mul_le_mul_of_nonneg_left A r.le]
  have d : dist (critical m c) y < 2*(α*‖y‖) := by
    linarith only [G.interior,e,dist_triangle (critical m c) (critical j c) y]
  exact H l L d.le le_rfl G (F m (B.trans_le b) (by
    linarith only [d,mul_le_mul_of_nonneg_right a r.le]))

public theorem Prevents.older (H : Prevents c y n (8*K) δ α)
    (r : 0 < ‖y‖) (p : 0 < α)
    (k : ‖y‖*‖dyn c n‖ ≤ K) (F : OlderHit c y t n (α*‖y‖)) :
    ∃ i : ℕ, i+t < n ∧ ‖y‖*‖dyn c i‖ ≤ 64*K ∧
      dist (critical i c) y ≤ α*‖y‖ ∧
      ¬ Backward.Inverse c (critical i c) c i (δ*‖y‖) := by
  obtain ⟨l,o,A,i,_,g,b,h,d,u,f,z,G⟩ := F
  have L : ‖y‖*‖dyn c l‖ ≤ 8*K := by
    linarith only [k,mul_le_mul_of_nonneg_left A r.le]
  refine ⟨i,by omega,?_,h,H o L (by linarith only [h,mul_pos p r]) u G⟩
  linarith only [L,mul_le_mul_of_nonneg_left b r.le]

end
end MandelbrotArea.Periods.Surgery.RootFloor
