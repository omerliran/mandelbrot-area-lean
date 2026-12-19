module

public import MandelbrotArea.SurgeryMassClockOccupation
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
# Growth of inverse derivative sums against spatial univalence scales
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

/-- Compare the sum through the return with each earlier sum at a
failure of univalence. The comparison is only needed at the first
failure for each radius. -/
@[expose] public def Bound (c : ℂ) (n : ℕ) (B ξ : ℝ) : Prop :=
  ∀ i < n, ∀ t : ℝ, 0 ≤ t → Fold c i (Real.exp t*‖critical n c‖) →
    Renorm.weights c n ≤ B*Real.exp (ξ*t)*Renorm.weights c i

public lemma Bound.mass (h : Bound c n B ξ) (s : c ∉ attracting) (e : 0 < B)
    (v : 0 ≤ t) (a : ∀ i ∈ I, i < n ∧ stretch c n i ≤ t) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ 2*B*Real.exp (ξ*t) := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have u := mul_pos (Real.exp_pos t) p
  have b : ‖critical n c‖ ≤ Real.exp t*‖critical n c‖ :=
    le_mul_of_one_le_left p.le (Real.one_le_exp_iff.mpr v)
  have J (i) (l : i ∈ I) : i < n ∧ ‖critical i c‖ ≤ Real.exp t*‖critical n c‖ := by
    obtain ⟨d,g⟩ := a _ l
    rw [← Real.exp_le_exp,Prefix.stretch,Real.exp_log (div_pos
      (norm_pos_iff.mpr (LocalSize.no_zero s i)) p),div_le_iff₀ p] at g
    exact ⟨d,g⟩
  rcases I.eq_empty_or_nonempty with rfl|⟨i,l⟩
  · rw [Finset.sum_empty]
    positivity
  obtain ⟨m,_,H⟩ := initial s u b
  have y := H.gap s u (J i l).2 b (J i l).1
  apply le_of_mul_le_mul_right _ (weights_pos c m)
  linarith only [H.occupation s u b J,h m (by omega) t v H.fold]

public theorem Bound.moment (h : Bound c n B ξ) (s : c ∉ attracting)
    (d : Contacts.Deep c n 1) (e : 0 < B) (v : 0 ≤ ξ) (w : ξ < α) :
    (∑ i ∈ Finset.range n, Real.exp (-α*stretch c n i)*‖dyn c (i+1)‖⁻¹) ≤
      2*B*Real.exp ξ/(1-Real.exp (-(α-ξ))) := by
  let f := fun i ↦ Real.exp (-ξ*stretch c n i)*‖dyn c (i+1)‖⁻¹
  by_contra! t
  have m : 2*B*Real.exp ξ/(1-Real.exp (-(α-ξ))) <
      ∑ i ∈ Finset.range n, Real.exp (-(α-ξ)*stretch c n i)*f i := by
    refine lt_of_lt_of_eq t (Finset.sum_congr rfl ?_)
    intro i _
    unfold f
    rw [← mul_assoc,← Real.exp_add,show -(α-ξ)*stretch c n i + -ξ*stretch c n i =
      -α*stretch c n i by ring]
  obtain ⟨x,o,I,y,u,r⟩ := VariableDisk.slice (sub_pos.mpr w) (by positivity) (stretch c n) f
    (fun _ l ↦ ⟨VariableDisk.nonnegative s d (Finset.mem_range.mp l),by unfold f; positivity⟩) m
  apply r.not_ge
  have g := h.mass s e (show 0 ≤ x+1 by positivity)
    (fun i l ↦ ⟨Finset.mem_range.mp (y l),(u i l).2.le⟩)
  have a := mul_le_mul_of_nonneg_left g (Real.exp_pos (-ξ*x)).le
  rw [Finset.mul_sum,mul_left_comm,← Real.exp_add,show -ξ*x+ξ*(x+1) = ξ by ring] at a
  refine le_trans ?_ a
  apply Finset.sum_le_sum
  intro i l
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (u i l).1 (neg_nonpos.mpr v))) (by positivity)

end MassClock

end
end MandelbrotArea.Periods.Surgery
