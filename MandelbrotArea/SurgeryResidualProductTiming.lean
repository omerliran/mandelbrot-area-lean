module

public import MandelbrotArea.SurgeryResidualProductRelative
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
# A short early visit before a close return of much smaller derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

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

public theorem timing (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ) (b : 0 < B)
    (a : 0 < A) (w : 2 ≤ H) (e : 0 < ε) (m : ℕ) (t : 0 < m) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j k, 2*i+j < n ∧ (∀ ℓ ≤ n, Visits.Low c H ℓ → i+j+ℓ < n) ∧
        m*(k+1) < i+1 ∧ ‖critical k c‖ < 32*‖critical n c‖ ∧
        dist (critical i c) (critical n c) < ε*‖critical n c‖ ∧
        A * ‖dyn c (i+1)‖ < ‖dyn c (n+1)‖ ∧
        ∀ y ∈ zeros c n, A*(‖critical j c‖^2*‖dyn c (i+1)‖) < dist y c*‖dyn c (n+1)‖ := by
  have f := one_pos.trans_le Span.scale_one
  let L := max (8192*(m:ℝ)^3*Span.scaleCost*B) (max Span.scaleCost (2*A*Span.scaleCost))
  have h : 8192*(m:ℝ)^3*Span.scaleCost*B ≤ L := le_max_left _ _
  have l : Span.scaleCost ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have g : 2*A*Span.scaleCost ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have q : 2*A ≤ L := (le_mul_of_one_le_right (by positivity) Span.scale_one).trans g
  obtain ⟨C,r,G⟩ := obstruction p l w
  filter_upwards [G s u b,relative (B:=B) s u p r (lt_min e one_pos)] with n F V
  intro D Z
  obtain ⟨i,j,I⟩ := F D Z
  have y := V D Z I.witness
  have E : dist (critical i c) (critical n c) ≤ ‖critical n c‖ :=
    y.le.trans (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
  obtain ⟨k,o,z⟩ := early s.2 I.witness E m t D h
  have P := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  have W : ‖critical i c‖ ≤ 2*‖critical n c‖ := by
    have J := dist_triangle (critical i c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at J
    linarith only [J,E]
  refine ⟨i,j,k,I.early,fun _ q ↦ I.low q,o,z,
    y.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) P.le),?_,?_⟩
  · rw [critical_step,critical_step]
    apply lt_of_mul_lt_mul_left _ f.le
    linarith only [mul_lt_mul_of_pos_right (witness_ratio s.2 I.witness) P,
      mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ ‖dyn c i‖*‖critical n c‖),
      mul_le_mul_of_nonneg_right W (by positivity : 0 ≤ A*Span.scaleCost*‖dyn c i‖)]
  intro v d
  rw [critical_step,critical_step]
  linarith only [mul_lt_mul_of_pos_right (I.witness.2.2 _ d) P,
    mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ ‖critical j c‖^2*‖dyn c i‖*‖critical n c‖),
    mul_le_mul_of_nonneg_right W (by positivity : 0 ≤ A*‖critical j c‖^2*‖dyn c i‖)]

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
