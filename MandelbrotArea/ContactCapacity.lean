module

public import MandelbrotArea.PreimageLogSpacing
public import MandelbrotArea.EqualEstimate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Bounded sets of points separated on the scale of the containing disk.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {h F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

@[expose] public def Capacity (K ε : ℝ) (n : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → ℂ) {a : ℂ} {D : ℝ}, 0 < D →
    (∀ i, dist (f i) a ≤ K*D) → (∀ i j, i ≠ j → ε*D ≤ dist (f i) (f j)) → Fintype.card ι ≤ n

public theorem capacity (K : ℝ) (v : 0 < ε) : ∃ n, Capacity K ε n := by
  classical
  obtain ⟨A,_,m,u⟩ := (isCompact_closedBall (0:ℂ) K).finite_cover_balls (half_pos v)
  let _ := m.fintype
  refine ⟨Fintype.card A,?_⟩
  intro ι _ f a D p k e
  let W (i : ι) := (f i-a)/(D:ℂ)
  have t (i) : ∃ z : A, dist (W i) z.val < ε/2 := by
    have l : W i ∈ closedBall (0:ℂ) K := by
      rw [mem_closedBall_zero_iff,show W i = _ from rfl,norm_div,Complex.norm_real,
        Real.norm_of_nonneg p.le,div_le_iff₀ p,← dist_eq_norm]
      exact k i
    obtain ⟨z,h⟩ := mem_iUnion.mp (u l)
    obtain ⟨t,w⟩ := mem_iUnion.mp h
    exact ⟨⟨z,t⟩,w⟩
  choose g s using t
  apply Fintype.card_le_of_injective g
  intro i j h
  by_contra q
  have l : dist (W i) (W j) < ε := by
    have b := s i
    rw [h] at b
    linarith only [b,s j,dist_triangle_right (W i) (W j) (g j).val]
  unfold W at l
  rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
    Real.norm_of_nonneg p.le,div_lt_iff₀ p,← dist_eq_norm] at l
  exact (e i j q).not_gt l

public theorem Capacity.list (s : Capacity K ε n) (p : 0 < D)
    (k : ∀ x ∈ U, dist x a ≤ K*D)
    (e : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ε*D ≤ dist x y) (f : U.Finite) :
    ∃ I : Finset ℂ, I.card ≤ n ∧ ∀ x ∈ U, x ∈ I := by
  refine ⟨f.toFinset,?_,fun _ h ↦ f.mem_toFinset.mpr h⟩
  rw [← Fintype.card_coe]
  exact s (fun x : ↥f.toFinset ↦ x.val) p (fun x ↦ k _ (f.mem_toFinset.mp x.property))
    (fun x y q ↦ e _ (f.mem_toFinset.mp x.property) _ (f.mem_toFinset.mp y.property)
      (fun m ↦ q (Subtype.ext m)))

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
