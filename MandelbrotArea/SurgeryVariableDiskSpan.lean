module

public import MandelbrotArea.SurgeryVariableDiskBlock
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Combining the counts over a finite time interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix

public lemma span (w : ∀ i ∈ I, i < n)
    (F : ∀ J : Finset ℕ, J ⊆ I → (∀ i ∈ J, ∀ j ∈ J, j-i < m) → J.card ≤ N) :
    I.card*m ≤ N*(n+m) := by
  by_cases o : m = 0
  · simp [o]
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases b : n ≤ m
    · have u := F I (Finset.Subset.refl _) (fun i _ j k ↦ by have := w j k; omega)
      exact Nat.mul_le_mul u (by omega)
    let f := fun i ↦ i < n-m
    let J := I.filter f
    let V := I.filter (fun i ↦ ¬f i)
    have p := ih (n-m) (by omega) (I:=J) (fun _ y ↦ (Finset.mem_filter.mp y).2)
      (fun _ z ↦ F _ (z.trans (Finset.filter_subset _ _)))
    have v : V.card ≤ N := by
      apply F V (Finset.filter_subset _ _)
      intro i y j k
      have t : ¬ i < n-m := (Finset.mem_filter.mp y).2
      have l := w j (Finset.mem_filter.mp k).1
      omega
    have e : J.card + V.card = I.card := Finset.card_filter_add_card_filter_not f
    rw [← e,Nat.add_mul,Nat.mul_add]
    rw [Nat.sub_add_cancel (by omega)] at p
    exact Nat.add_le_add p (Nat.mul_le_mul_right _ v)

public theorem blocks :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {m n : ℕ} {r D : ℝ} {I : Finset ℕ},
      0 < r → 0 < D → m ≤ n →
      (∀ i, i+1 < m → 4*r ≤ ‖critical i c‖) →
      (∀ i ∈ I, i < n ∧ r ≤ ‖critical i c‖ ∧ ‖critical i c‖ ≤ 3*r ∧
        D ≤ ‖dyn c (i+1)‖ ∧ ‖dyn c (i+1)‖ ≤ 16*D) →
      (I.card:ℝ)*m ≤ C*n := by
  obtain ⟨N,F⟩ := block
  refine ⟨2*((N:ℝ)+1),by positivity,?_⟩
  intro c m n r D I p d l k h
  have J : I.card*m ≤ N*(n+m) := span (fun i a ↦ (h i a).1)
    (fun _ H ↦ F p d k (fun i a ↦ (h i (H a)).2))
  have t : (I.card:ℝ)*m ≤ (N:ℝ)*((n:ℝ)+m) := by exact_mod_cast J
  have b : (m:ℝ) ≤ n := by exact_mod_cast l
  linarith only [t,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) n]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
