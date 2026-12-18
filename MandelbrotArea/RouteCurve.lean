module

public import MandelbrotArea.RouteCoverage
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
# Uniformly thick paths to centers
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
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages
namespace Route

variable {s t : ℝ} {γ Z₀ : ℝ → ℂ}

public theorem discretize (p : 0 < D) (a : s ≤ t) (b : t-s ≤ m*D)
    (h : ContinuousOn γ (Icc s t)) (k : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v →
      dist (γ v) (γ u) ≤ v-u)
    (v : ContinuousOn Z₀ (Icc s t)) (w : ∀ u ∈ Icc s t, ∃ g, Pull (γ u) (reach*D) n g ∧ g (γ u) = Z₀ u)
    (r : ∀ u ∈ Icc s t, (quad (γ u))^[n] (Z₀ u) = 0) (e : Z₀ t = γ t) :
    Walk n D m (γ s) (Z₀ s) := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at b
    obtain rfl : s = t := by linarith
    obtain ⟨g,q,j⟩ := w s (by simp)
    rw [e] at j ⊢
    exact Walk.stop _ q j
  | succ m ih =>
    let x := min t (s+D)
    have l := left_mem_Icc.mpr a
    have i : x ∈ Icc s t := ⟨le_min a (by linarith),min_le_left _ _⟩
    have q : x ≤ s+D := min_le_right _ _
    have u : Icc x t ⊆ Icc s t := Icc_subset_Icc i.1 le_rfl
    have y : Icc s x ⊆ Icc s t := Icc_subset_Icc le_rfl i.2
    have m' : t-x ≤ m*D := by
      rw [Nat.cast_succ] at b
      unfold x
      rcases le_total t (s+D) with j|j
      · rw [min_eq_left j,sub_self]; positivity
      rw [min_eq_right j]
      linarith only [b]
    have d : MapsTo γ (Icc s x) (ball (γ s) (reach*D)) := fun u z ↦
      mem_ball.mpr (by linarith only [k _ l _ (y z) z.1,z.2,q,p,width p])
    obtain ⟨g,f,j⟩ := w _ l
    have c := identify isPreconnected_Icc (h.mono y) (v.mono y) d f
      (fun _ m ↦ r _ (y m)) (left_mem_Icc.mpr i.1) j _ (right_mem_Icc.mpr i.1)
    have a₁ := ih i.2 m' (h.mono u) (fun _ a _ b ↦ k _ (u a) _ (u b))
      (v.mono u) (fun _ m ↦ w _ (u m)) (fun _ m ↦ r _ (u m))
    rw [← j]
    exact Walk.take f (by linarith only [q,k _ l _ i i.1] : dist (γ x) (γ s) ≤ D)
      (by rw [c]; exact a₁)

@[expose] public def Path (c : ℂ) (n : ℕ) (δ A : ℝ) :=
  ∃ (T : ℝ) (γ Z : ℝ → ℂ), 0 < T ∧ γ 0 = c ∧
    ContinuousOn γ (Icc 0 T) ∧
    (∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v → dist (γ v) (γ u) ≤ v-u) ∧
    ContinuousOn Z (Icc 0 T) ∧
    (∀ u ∈ Icc 0 T, clear (γ u) (δ*T) n) ∧
    (∀ u ∈ Icc 0 T, (quad (γ u))^[n] (Z u) = 0) ∧ Z T = γ T ∧ phaseValue c n (Z 0) ≤ A

/-- Only the continuously chosen root needs to extend across each disk. -/
@[expose] public def Tube (c : ℂ) (n : ℕ) (δ A : ℝ) :=
  ∃ (T : ℝ) (γ Z : ℝ → ℂ), 0 < T ∧ γ 0 = c ∧
    ContinuousOn γ (Icc 0 T) ∧
    (∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v → dist (γ v) (γ u) ≤ v-u) ∧
    ContinuousOn Z (Icc 0 T) ∧
    (∀ u ∈ Icc 0 T, ∃ g, Pull (γ u) (δ*T) n g ∧ g (γ u) = Z u) ∧
    (∀ u ∈ Icc 0 T, (quad (γ u))^[n] (Z u) = 0) ∧ Z T = γ T ∧ phaseValue c n (Z 0) ≤ A

public theorem Path.tube (p : 0 < δ) (v : Path c n δ A) : Tube c n δ A := by
  obtain ⟨T,γ,Z,l,o,h,k,a,r,t,e,d⟩ := v
  exact ⟨T,γ,Z,l,o,h,k,a,fun x j ↦ moving (r _ j) le_rfl (t _ j) (by positivity),t,e,d⟩

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
