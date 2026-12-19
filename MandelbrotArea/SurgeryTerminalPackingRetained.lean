module

public import MandelbrotArea.SurgeryTerminalPackingSparse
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
# Polynomial visit counts at shielded returns without terminal isolation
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

public theorem retained (b : 1 ≤ B) (p : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {k : ℕ} {A T : ℝ} {I : Finset ℕ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ → 1 ≤ T → 1 ≤ A →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖dyn c (i+1)‖⁻¹ ≤ A) →
      (∀ i ∈ I, ∀ j ∈ I, ‖dyn c (j+1)‖ ≤ 4*‖dyn c (i+1)‖) →
      (I.card:ℝ) ≤ C*A^2*T^4 := by
  obtain ⟨σ,M,e,v,F⟩ := lags b p
  refine ⟨((M:ℝ)+1)*(4/σ)^2,by positivity,?_⟩
  intro c k A T I s h y t a u V
  obtain ⟨S,m,G⟩ := F s h y
  have r := norm_pos_iff.mpr (s.no_center k)
  let R := (T*‖critical k c‖)^2
  let d := σ*‖critical k c‖^2/A
  have z : 0 < d := by unfold d; positivity
  let X := fun i ↦ critical (i+1) c-c
  have Q (i) (x : i ∈ I) (j) (w : j ∈ I) (l : i ≤ j) (f : dist (X i) (X j) < d) :
      k-j+i ∈ S := by
    apply G i j l (u j w).1 (V i x j w)
    unfold X at f
    rw [dist_sub_right] at f
    apply f.trans_le
    unfold d
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have Z := (u j w).2.2
    exact (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (s.nonzero (j+1)))).mpr Z
  obtain ⟨J,l,U,g⟩ := sparse z Q
  have D : d ≤ R := by
    apply le_trans (b:=‖critical k c‖^2)
    · unfold d
      exact (div_le_self (by positivity) a).trans (mul_le_of_le_one_left (by positivity) v)
    exact pow_le_pow_left₀ r.le (le_mul_of_one_le_left r.le t) 2
  have H : ∑ _i ∈ J, d^2 ≤ (4*1*R)^2 := by
    refine Gap.pack (X:=X) (W:=fun _ ↦ d) (by unfold R; positivity) zero_le_one
      (fun _ _ ↦ z.le) ?_ (fun _ _ ↦ by linarith only [z,D]) ?_
    · intro i f
      unfold X
      rw [← dist_eq_norm,square_distance]
      exact pow_le_pow_left₀ (norm_nonneg _) (u i (l f)).2.1 2
    simpa only [one_mul] using g
  have P : (J.card:ℝ) ≤ (4/σ)^2*A^2*T^4 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos z)
    rw [Finset.sum_const,nsmul_eq_mul] at H
    apply H.trans_eq
    unfold R d
    field_simp
  have q : (S.card:ℝ) ≤ (M:ℝ)+1 := (Nat.cast_le.mpr m).trans (by linarith)
  rw [mul_assoc ((M:ℝ)+1),mul_assoc ((M:ℝ)+1)]
  exact le_trans (by exact_mod_cast U) (mul_le_mul q P (by positivity) (by positivity))

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
