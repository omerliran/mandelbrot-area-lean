module

public import MandelbrotArea.SurgeryTerminalPackingDistance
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
# Fourth-power visit bound from relative derivatives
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

/-- No assumptions on intervening times. Each marked visit need only
have terminal-to-local derivative ratio at most B. -/
public theorem visits (s : c ∉ attracting) (u : Contacts.Deep c n 2)
    (t : 1 ≤ T) (b : 1 ≤ B)
    (h : ∀ i ∈ I, i < n ∧ ‖critical i c‖ ≤ T*‖critical n c‖ ∧
      ‖dyn c (n+1)‖ ≤ B*‖dyn c (i+1)‖) :
    (I.card:ℝ) ≤ (512*B*T^2)^2 := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have a := one_pos.trans_le b
  let X := fun i ↦ critical (i+1) c-c
  let R := (T*‖critical n c‖)^2
  let r := ‖critical n c‖^2
  have E : ∑ _i ∈ I, r^2 ≤ (4*(128*B)*R)^2 := by
    apply Gap.pack (X:=X) (W:=fun _ ↦ r) (by unfold R; positivity)
      (by positivity) (fun _ _ ↦ by unfold r; positivity)
    · intro i k
      unfold X R
      rw [← dist_eq_norm,square_distance]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i k).2.1 2
    · intro i k
      apply le_trans (b:=R)
      · exact pow_le_pow_left₀ p.le (le_mul_of_one_le_left p.le t) 2
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [b])
    intro i y j z l
    unfold X
    rw [dist_sub_right]
    rcases lt_or_gt_of_ne l with l|l
    · exact constant_distance s u l (h _ z).1 (h _ z).2.2
    rw [dist_comm]
    exact constant_distance s u l (h _ y).1 (h _ y).2.2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (sq_pos_of_pos p))
  unfold r R at E
  rw [Finset.sum_const,nsmul_eq_mul] at E
  exact E.trans_eq (by ring)

public theorem inverse_mass (s : c ∉ attracting) (u : Contacts.Deep c n 2)
    (t : 1 ≤ T) (k : 1 ≤ K) (a : 1 ≤ A) (e : ‖dyn c (n+1)‖ ≤ K)
    (h : ∀ i ∈ I, i < n ∧ ‖critical i c‖ ≤ T*‖critical n c‖ ∧
      ‖dyn c (i+1)‖⁻¹ ≤ A) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ (512*(K*A)*T^2)^2*A := by
  have f : (I.card:ℝ) ≤ (512*(K*A)*T^2)^2 := by
    apply visits s u t (one_le_mul_of_one_le_of_one_le k a)
    intro i l
    obtain ⟨x,y,z⟩ := h i l
    have d := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
    rw [← one_div,div_le_iff₀ d] at z
    refine ⟨x,y,e.trans ?_⟩
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) z
  apply le_trans _ (mul_le_mul_of_nonneg_right f (by positivity))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i l ↦ (h i l).2.2

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
