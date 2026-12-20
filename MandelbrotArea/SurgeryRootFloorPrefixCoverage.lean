module

public import MandelbrotArea.SurgeryRootFloorPrefixBarrier
public import MandelbrotArea.RimReturnGapTubeQuiet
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
# Coverage from a short list of failed inverses in the initial block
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

/-- A sufficient test stated using only the nearest-centre gain,
terminal derivative, preimages of zero and data from a prefix. -/
public theorem prefix_coverage (b k : ℕ) (a : 1 ≤ K) (p : 0 < η) :
    ∃ γ B : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ 1 ≤ B ∧
      ∀ {c : ℂ} {δ : ℝ}, c ∈ exceptional → 0 < δ →
        (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧
          (2*scaleCost*‖dyn c (n+1)‖ < γ ∨ ¬ Shielded c n B ∨ δ ≤ Contacts.gain c n) ∧
          ∃ t : ℕ, n+1 ≤ b*t ∧
            (∀ i < t, (1-γ)*‖critical n c‖ ≤ ‖critical i c‖) ∧
            (slowFailures c n t η (516^(k+1+b))).card ≤ k) →
        Ample c := by
  obtain ⟨γ,B,u,v,w,H⟩ := prefix_barrier b k a p
  refine ⟨γ,B,u,v,w,?_⟩
  intro c δ s d h
  by_contra f
  obtain ⟨n,⟨e,q,t,l,y,m⟩,A,G⟩ :=
    (h.and_eventually ((H s.2 f).and (PhaseTube.quiet s f w d))).exists
  obtain ⟨Y,Z⟩ := A e t l y m
  exact (G Z).not_ge ((q.resolve_left Y.not_gt).resolve_left (not_not.mpr Z))

end
end MandelbrotArea.Periods.Surgery.RootFloor
