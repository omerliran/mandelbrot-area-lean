module

public import MandelbrotArea.SurgeryTerminalPackingCluster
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
# Greedy thinning with finitely many allowed time differences
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TerminalPacking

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
open VariableDisk
open Gap.ContactsAtScale

public lemma sparse {X : ℕ → ℂ} {S : Finset ℕ} (p : 0 < d)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → dist (X i) (X j) < d → k-j+i ∈ S) :
    ∃ J : Finset ℕ, J ⊆ I ∧ I.card ≤ S.card*J.card ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → d ≤ dist (X i) (X j) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|o
    · exact ⟨∅,by simp⟩
    obtain ⟨a,m,f⟩ := I.exists_max_image id o
    let V := I.filter fun i ↦ dist (X i) (X a) < d
    let U := I.filter fun i ↦ ¬ dist (X i) (X a) < d
    have b : a ∉ U := by
      intro y
      exact (Finset.mem_filter.mp y).2 (by rw [dist_self]; exact p)
    have t : U ⊂ I := ⟨Finset.filter_subset _ _,fun e ↦ b (e m)⟩
    have E : V.card ≤ S.card := by
      let g := fun i ↦ k-a+i
      have C : V.image g ⊆ S := by
        intro x r
        obtain ⟨i,w,rfl⟩ := Finset.mem_image.mp r
        obtain ⟨u,v⟩ := Finset.mem_filter.mp w
        exact h i u a m (f i u) v
      have G : Injective g := fun _ _ e ↦ Nat.add_left_cancel e
      rw [← Finset.card_image_of_injective _ G]
      exact Finset.card_le_card C
    obtain ⟨J,l,r,H⟩ := ih U t (fun i x j y ↦ h i (t.1 x) j (t.1 y))
    refine ⟨insert a J,Finset.insert_subset m (l.trans t.1),?_,?_⟩
    · have e : V.card + U.card = I.card := Finset.card_filter_add_card_filter_not _
      rw [Finset.card_insert_of_notMem (fun x ↦ b (l x)),Nat.mul_add,Nat.mul_one]
      omega
    intro i a₁ j a₂ u
    rcases Finset.mem_insert.mp a₁ with rfl|x <;> rcases Finset.mem_insert.mp a₂ with rfl|y
    · exact (u rfl).elim
    · rw [dist_comm]
      exact le_of_not_gt (Finset.mem_filter.mp (l y)).2
    · exact le_of_not_gt (Finset.mem_filter.mp (l x)).2
    exact H _ x _ y u

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
