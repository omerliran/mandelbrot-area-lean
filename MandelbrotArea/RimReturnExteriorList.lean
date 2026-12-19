module

public import MandelbrotArea.RimReturnExteriorPrice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Adding punctures in order while tracking one derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

@[expose] public def cut (U : Set ℂ) (I : Finset ℕ) (Y : ℕ → ℂ → ℂ) :=
  {z ∈ U | ∀ j ∈ I, z ≠ Y j 0}

public lemma cut_insert :
    cut U (insert i I) Y = cut U I Y \ {Y i 0} := by
  ext z
  simp only [cut,mem_ofPred_eq,Finset.forall_mem_insert,Set.mem_sdiff,mem_singleton_iff]
  tauto

public structure Ordered (c : ℂ) (U : Set ℂ) (I : Finset ℕ)
    (Y : ℕ → ℂ → ℂ) (X : ℕ → ℂ) : Prop where
  sheet : ∀ i ∈ I, Sheet (Y i)
  into : ∀ i ∈ I, MapsTo (Y i) disk U
  mark : ∀ i ∈ I, X i ∈ disk
  common : ∀ i ∈ I, Y i (X i) = c
  omits : ∀ i ∈ I, ∀ j ∈ I, j < i → Y j 0 ∉ Y i '' disk

@[expose] public def cost (I : Finset ℕ) (X : ℕ → ℂ) :=
  ∑ i ∈ I, Punctured.loss (X i)

public lemma cost_nn (I : Finset ℕ) (X : ℕ → ℂ) : 0 ≤ cost I X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public lemma Ordered.descend (h : Ordered c U I Y X) (p : Projection c U F) :
    ∃ G : ℂ → ℂ, Projection c (cut U I Y) G ∧
      ‖deriv G 0‖*(1+cost I X/32) ≤ ‖deriv F 0‖ := by
  induction I using Finset.induction_on_max with
  | empty =>
    refine ⟨F,?_,?_⟩
    · exact narrow p fun _ y ↦ y.1
    simp [cost]
  | insert i I v ih =>
    have d := Finset.subset_insert i I
    have m := Finset.mem_insert_self i I
    have h₀ : Ordered c U I Y X := ⟨fun j l ↦ h.sheet j (d l),fun j l ↦ h.into j (d l),
      fun j l ↦ h.mark j (d l),fun j l ↦ h.common j (d l),
      fun j l k t ↦ h.omits j (d l) k (d t)⟩
    obtain ⟨H,b,w⟩ := ih h₀
    have u : MapsTo (Y i) disk (cut U I Y) := by
      intro z t
      refine ⟨h.into i m t,fun j a e ↦ h.omits i m j (d a) (v j a) ⟨z,t,e⟩⟩
    obtain ⟨G,k,y⟩ := price b (h.sheet i m) u (h.mark i m) (h.common i m)
    refine ⟨G,by rw [cut_insert];exact k,?_⟩
    have q : 0 ≤ Punctured.loss (X i) := sq_nonneg _
    have a : ‖deriv G 0‖ ≤ ‖deriv H 0‖ :=
      y.trans (mul_le_of_le_one_right (norm_nonneg _) (by linarith only [q]))
    rw [show cost (insert i I) X = Punctured.loss (X i) + cost I X from
      Finset.sum_insert (fun t ↦ lt_irrefl i (v i t))]
    linarith only [y,w,mul_le_mul_of_nonneg_right a q,
      mul_le_mul_of_nonneg_right a (cost_nn I X)]

public lemma Ordered.bound (h : Ordered c U I Y X) (p : Projection c U F)
    (v : 0 < ‖deriv F 0‖)
    (m : MapsTo F (ball 0 (9999/10000)) (cut U I Y)) :
    cost I X ≤ 1/100 := by
  obtain ⟨G,a,u⟩ := h.descend p
  have y := compare a p.ana m p.at_zero (by norm_num) (by norm_num)
  apply le_of_mul_le_mul_left _ v
  linarith only [u,y,mul_le_mul_of_nonneg_right y (cost_nn I X),v]

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
