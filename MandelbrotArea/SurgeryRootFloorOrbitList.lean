module

public import MandelbrotArea.SurgeryRootFloorOrbitTotal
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
# Uniform estimates away from a finite list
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

public theorem list_at (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ F : Finset ℂ, F.card*ε ≤ 18 ∧ ∀ x, x ∈ F ↔ ¬Limited c x ε := by
  let K := {x | ¬Limited c x ε}
  have bound (B : Finset ℂ) (u : (B:Set ℂ) ⊆ K) : (B.card:ℝ)*ε ≤ 18 := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      mass_total s (F:=B) (fun _ ↦ ε) (fun _ l ↦ ⟨p,u l⟩)
  have t : K.Finite := by
    by_contra h
    obtain ⟨n,l⟩ := exists_nat_gt (18/ε)
    obtain ⟨B,u,V⟩ := Set.Infinite.exists_subset_card_eq h n
    have b := bound B u
    rw [V] at b
    exact ((div_lt_iff₀ p).mp l).not_ge b
  refine ⟨t.toFinset,bound _ (fun _ l ↦ t.mem_toFinset.mp l),fun x ↦ t.mem_toFinset⟩

/-- On any compact set without a point above the given threshold,
a single radius and a single cutoff suffice. -/
public theorem uniform_limited (k : IsCompact V₀) (a : ∀ x ∈ V₀, Limited c x ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ V₀, ∀ I : Finset ℕ,
      (∀ i ∈ I, i ≤ n ∧ dist (critical i c) x ≤ r) →
      (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ ε*weights c n := by
  choose! r p b using a
  obtain ⟨B,S,T⟩ := k.elim_nhds_subcover (fun x ↦ ball x (r x/2))
    (fun x l ↦ ball_mem_nhds _ (half_pos (p x l)))
  rcases B.eq_empty_or_nonempty with t|w
  · rw [t] at T
    refine ⟨1,one_pos,Eventually.of_forall fun _ x l ↦ ?_⟩
    simpa using T l
  obtain ⟨z,f,u⟩ := B.exists_min_image r w
  refine ⟨r z/2,half_pos (p z (S _ f)),?_⟩
  filter_upwards [(Finset.eventually_all B).mpr (fun y l ↦ b y (S y l))]
    with n h x l I v
  obtain ⟨y,Y⟩ := mem_iUnion.mp (T l)
  obtain ⟨g,m⟩ := mem_iUnion.mp Y
  apply h _ g
  intro i t
  refine ⟨(v i t).1,?_⟩
  have e : dist x y < r y/2 := m
  linarith only [e,u y g,(v i t).2,dist_triangle (critical i c) x y]

end
end MandelbrotArea.Periods.Surgery.RootFloor
