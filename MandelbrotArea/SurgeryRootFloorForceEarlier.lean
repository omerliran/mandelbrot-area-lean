module

public import MandelbrotArea.SurgeryRootFloorForcePair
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
# A controlled earlier failure without assumptions on middle visits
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

/-- If a low-score component is absent, one can step back by a
whole block or enter the prefix, retaining control of the failure. -/
public theorem force_earlier (b : ℕ) (K : ℝ) (u : 0 < δ) (v : δ ≤ 1/4) :
    ∃ γ D : ℝ, 0 < γ ∧ γ ≤ δ ∧ 0 < D ∧
      ∀ {c y : ℂ} {t n : ℕ}, c ∉ attracting → 0 < ‖y‖ → n+1 ≤ b*t →
        (∀ i < t, ‖y‖ ≤ ‖critical i c‖) →
        ‖y‖*‖dyn c n‖ ≤ K → MissesScore c t n D →
        dist (critical n c) y ≤ γ*‖y‖ →
        ¬ Backward.Inverse c (critical n c) c n (γ*‖y‖) →
        ∃ i < n, (i < t ∨ i+t < n) ∧ timed c i ≤ 516*timed c n ∧
          Unprotected c y (δ*‖y‖) i := by
  obtain ⟨α,D,a,j,d,H⟩ := prevent_hits b (8*K) u v
  obtain ⟨γ,p,l,Y⟩ := force_pair a (by linarith only [j,v])
  refine ⟨γ,D,p,by linarith only [j,u,l],d,?_⟩
  intro c y t n s r I f k M m B
  obtain ⟨o,i,F,Q⟩ := Y s r f m B
  obtain ⟨w,z,A,G,R,X,g,x,T⟩ := pair_membership.mp F
  have h : dist (critical i c) y < 2*(α*‖y‖) := by
    linarith only [T.interior,X,G,m,mul_le_mul_of_nonneg_right l r.le,
      dist_triangle (critical i c) (critical o c) y,
      dist_triangle (critical o c) (critical n c) y]
  have L : ‖y‖*‖dyn c o‖ ≤ 8*K := by
    linarith only [k,mul_le_mul_of_nonneg_left A r.le]
  refine ⟨i,T.prior.trans_le w,by omega,Q,?_,H s r I f M w L h.le ?_ T⟩
  · linarith only [h,mul_le_mul_of_nonneg_right j r.le]
  linarith only [X,mul_pos a r]

end
end MandelbrotArea.Periods.Surgery.RootFloor
