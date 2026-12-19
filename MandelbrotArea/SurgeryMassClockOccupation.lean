module

public import MandelbrotArea.SurgeryMassClockCollision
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
# Disjoint copies of the inverse derivative mass after near visits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassClock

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

public lemma Initial.transfer (H : Initial c m r) (s : c ∉ attracting) (p : 0 < r)
    (a : ‖critical i c‖ ≤ r) (l : k ≤ m) :
    ‖dyn c (i+1)‖⁻¹*‖dyn c k‖⁻¹ ≤ 2*‖dyn c (k+(i+1))‖⁻¹ := by
  have G := (physical_growth ((iterate_entire c k).mono (subset_univ _))
    (H.inj l) (z:=critical (i+1) c) (by linarith only [next a,pow_pos p 2])).2
  rw [(state c c k).2.deriv] at G
  change _ ≤ 2*‖dyn c k‖ at G
  have u := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
  have v := norm_pos_iff.mpr (no_short_of_out s k).nonzero
  have w := norm_pos_iff.mpr (no_short_of_out s (k+(i+1))).nonzero
  field_simp
  rw [dyn_add c (i+1) k,norm_mul]
  linarith only [mul_le_mul_of_nonneg_right G u.le]

/-- Every visit is followed by a disjoint copy of a fixed fraction of the
initial mass. The remaining time after the last visit also suffices. -/
public theorem Initial.occupation (H : Initial c m r) (s : c ∉ attracting) (p : 0 < r)
    (b : ‖critical n c‖ ≤ r) (a : ∀ i ∈ I, i < n ∧ ‖critical i c‖ ≤ r) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹)*Renorm.weights c m ≤ 2*Renorm.weights c n := by
  let U := I ×ˢ Finset.range (m+1)
  let f := fun u : ℕ × ℕ ↦ u.2 + (u.1+1)
  have mem (u : ℕ × ℕ) (h : u ∈ U) : u.1 ∈ I ∧ u.2 ≤ m := by
    unfold U at h
    rw [Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at h
    exact h
  have D : U.image f ⊆ Finset.range (n+1) := by
    intro x y
    obtain ⟨u,t,rfl⟩ := Finset.mem_image.mp y
    obtain ⟨l,k⟩ := mem _ t
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.add_le_add_right k (u.1+1)).trans (H.gap s p (a _ l).2 b (a _ l).1)))
  have F : InjOn f U := by
    intro x y z t e
    obtain ⟨u,v⟩ := mem x y
    obtain ⟨w,h⟩ := mem z t
    unfold f at e
    rcases lt_trichotomy x.1 z.1 with l|l|l
    · have := H.gap s p (a _ u).2 (a _ w).2 l
      omega
    · exact Prod.ext l (by omega)
    have := H.gap s p (a _ w).2 (a _ u).2 l
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i ↦ ‖dyn c i‖⁻¹) D
      (fun _ _ _ ↦ by positivity)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_image F]
  unfold U f Renorm.weights
  rw [Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i u
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun k v ↦ H.transfer s p (a _ u).2 (Nat.le_of_lt_succ (Finset.mem_range.mp v))

end MassClock

end
end MandelbrotArea.Periods.Surgery
