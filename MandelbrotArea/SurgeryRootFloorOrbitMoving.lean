module

public import MandelbrotArea.SurgeryRootFloorOrbitList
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
# Uniform control on arbitrary moving disks
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

variable {α β γ : ℝ} {J : Finset ℤ}

variable {F : Finset ℂ} {V₀ : Set ℂ}

/-- The disk may vary with both the time and the chosen visits. -/
public theorem moving_disks (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ F : Finset ℂ, F.card*ε ≤ 18 ∧ (∀ y ∈ F, ¬Light c y) ∧
      ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : ℂ, (∀ y ∈ F, δ ≤ dist x y) → ∀ I : Finset ℕ,
      (∀ i ∈ I, i ≤ n ∧ dist (critical i c) x ≤ r) →
      (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ ε*weights c n := by
  obtain ⟨F,b,P⟩ := list_at s p
  refine ⟨F,b,fun y l h ↦ (P y).mp l (h _ p),?_⟩
  intro δ d
  let K := orbitSet c ∩ {z | ∀ y ∈ F, δ/2 ≤ dist z y}
  have g : IsCompact K := by
    apply (orbitSet_compact s).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have q (x) (l : x ∈ K) : Limited c x ε := by
    by_contra t
    have v := l.2 x ((P x).mpr t)
    rw [dist_self] at v
    exact (half_pos d).not_ge v
  obtain ⟨R,u,G⟩ := uniform_limited g q
  refine ⟨min R δ/2,half_pos (lt_min u d),?_⟩
  filter_upwards [G] with n A x t I f
  rcases I.eq_empty_or_nonempty with rfl|⟨j,l⟩
  · rw [Finset.sum_empty]
    exact (mul_pos p (weights_pos _ _)).le
  apply A (critical j c)
  · refine ⟨critical_in_orbit _ _,fun y w ↦ ?_⟩
    linarith only [t y w,(f _ l).2,min_le_right R δ,dist_comm (critical j c) x,
      dist_triangle x (critical j c) y]
  intro i v
  refine ⟨(f i v).1,?_⟩
  linarith only [(f _ l).2,(f _ v).2,min_le_left R δ,dist_comm (critical j c) x,
    dist_triangle (critical i c) x (critical j c)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
