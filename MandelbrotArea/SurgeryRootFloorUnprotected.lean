module

public import MandelbrotArea.SurgeryRootFloorProtectedDouble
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
# Passing a failed inverse to a much earlier visit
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


/-- A failure of protection includes the specified proximity to y. -/
@[expose] public def Unprotected (c y : ℂ) (R : ℝ) (n : ℕ) : Prop :=
  dist (critical n c) y < R ∧ ¬ Backward.Inverse c (critical n c) c n R

public lemma Unprotected.mono (h : Unprotected c y r n) (l : r ≤ R) :
    Unprotected c y R n :=
  ⟨h.1.trans_le l,fun g ↦ h.2 (inverse_reduce g (dist_nonneg.trans_lt h.1) l)⟩

/-- A single failure can be propagated back by an arbitrary fixed
time factor, keeping both the target and a bound on the radius. -/
public theorem unprotected_earlier (m : ℕ) (p : 0 < δ) (v : δ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → (∀ i < n, ‖y‖ ≤ ‖critical i c‖) →
      Unprotected c y (γ*‖y‖) n →
      ∃ i : ℕ, 2^m*i ≤ n ∧ Unprotected c y (δ*‖y‖) i := by
  obtain ⟨γ,o,l,H⟩ := protected_reach m p v
  refine ⟨γ,o,l,?_⟩
  intro c y n s r h u
  by_contra q
  apply u.2
  apply H s r (Nat.lt_mul_div_succ n (by positivity : 0 < (2:ℕ)^m)) h _ u.1
  intro i w e
  by_contra f
  exact q ⟨i,(Nat.mul_le_mul_left _ (Nat.le_of_lt_succ w)).trans (Nat.mul_div_le ..),e,f⟩

public lemma Unprotected.positive (h : Unprotected c y r n) : 0 < n := by
  by_contra! f
  have e : n = 0 := by omega
  subst n
  exact h.2 (Backward.trivial_inverse c (dist_nonneg.trans_lt h.1))

end
end MandelbrotArea.Periods.Surgery.RootFloor
