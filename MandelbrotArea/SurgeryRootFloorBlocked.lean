module

public import MandelbrotArea.SurgeryRootFloorTimedClearance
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
# Obstructions to straight segments at late returns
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


/-- Three explicit ways a straight route can be blocked. The last
one needs two distinct inner values close to one another. -/
@[expose] public def Blocked (c : ℂ) (n t : ℕ) (ε : ℝ) : Prop :=
  (∃ i < t, ‖critical i c‖ < 4*(ε*‖critical n c‖)) ∨
  (∃ i < t, dist (critical i c) (critical n c) < 4*(ε*‖critical n c‖)) ∨
  (∃ i < t, ∃ k < t, ‖critical i c‖+2*(ε*‖critical n c‖) < ‖critical n c‖ ∧
     ‖critical k c‖+2*(ε*‖critical n c‖) < ‖critical n c‖ ∧
     dist (critical i c) (critical k c) < 2*(ε*‖critical n c‖) ∧
     critical i c ≠ critical k c)

public theorem blocked_of_no_access (p : 0 < ε) (f : ¬ Access c n t ε) :
    Blocked c n t ε := by
  by_contra g
  unfold Blocked at g
  push Not at g
  apply f
  exact straight_passage
    (by rw [← mul_assoc,one_div,inv_mul_cancel₀ p.ne',one_mul]) g.1 g.2.1 g.2.2

public theorem access_shield (b : ℕ) (a : 1 ≤ K) (p : 0 < ε) (v : ε ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ¬ Shielded c n B →
        ∀ t : ℕ, n+1 ≤ b*t → ¬ Access c n t ε := by
  obtain ⟨δ,u,w,Y⟩ := access_eventual b a p v
  refine ⟨2*K/δ,(le_div_iff₀ u).mpr (by linarith only [a,w]),?_⟩
  intro c s f
  filter_upwards [Y s f] with n q k g t I h
  exact g (disk_shield s u w k (q k t I h))

public theorem unshielded_blocked (b : ℕ) (a : 1 ≤ K) (p : 0 < ε) (v : ε ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ¬ Shielded c n B →
        ∀ t : ℕ, n+1 ≤ b*t → Blocked c n t ε := by
  obtain ⟨B,l,H⟩ := access_shield b a p v
  exact ⟨B,l,fun s f ↦ (H s f).mono fun _ q k g t I ↦ blocked_of_no_access p (q k g t I)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
