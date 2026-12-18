module

public import MandelbrotArea.SurgeryProductLeapBranch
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
# A shorter critical return unless all comparable visits in a long range expand
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductLeap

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
open ProductCopy

/-- At a candidate length j+1 and temporal resolution (n+1)/q, every
comparable return up to almost twice this length expands. -/
public structure Sharp (c : ℂ) (n j q : ℕ) (T B : ℝ) : Prop where
  least : ∀ k ≤ j, ‖critical j c‖ ≤ ‖critical k c‖
  absent : ∀ k, q*(k+1)+(n+1) ≤ q*(j+1) →
    T*‖critical j c‖ < ‖critical k c‖
  expands : ∀ k ≤ n, q*(k+1)+2*(n+1) ≤ 2*(q*(j+1)) →
    ‖critical k c‖ ≤ T*‖critical j c‖ → B < ‖dyn c (k+1)‖

public theorem step (f : 1 ≤ K)
    (h : ∀ k ≤ n, n+1 < q*(k+1) → ‖dyn c (k+1)‖ ≤ B →
      ∃ r, 2*(r+1) ≤ k+1 ∧ ‖critical r c‖ ≤ K*‖critical k c‖)
    (v : 2*(n+1) < q*(j+1))
    (w : ∀ k ≤ j, ‖critical j c‖ ≤ ‖critical k c‖)
    (g : ¬Sharp c n j q T B) :
    ∃ r, q*(r+1)+(n+1) ≤ q*(j+1) ∧ ‖critical r c‖ ≤ K*T*‖critical j c‖ := by
  have y (k) (z : ‖critical k c‖ ≤ T*‖critical j c‖) :
      K*‖critical k c‖ ≤ K*T*‖critical j c‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left z (zero_le_one.trans f)
  by_contra! z
  have p (k) (l : q*(k+1)+(n+1) ≤ q*(j+1)) :
      T*‖critical j c‖ < ‖critical k c‖ := by
    by_contra! e
    exact (z k l).not_ge ((le_mul_of_one_le_left (norm_nonneg _) f).trans (y k e))
  refine g ⟨w,p,?_⟩
  intro k l d e
  by_contra! a
  have r := lt_of_not_ge (fun b ↦ (p k b).not_ge e)
  obtain ⟨m,o,b⟩ := h k l (by omega) a
  have i := Nat.mul_le_mul_left q o
  rw [mul_left_comm q 2] at i
  exact (z m (by omega)).not_ge (b.trans (y k e))

end ProductLeap

end
end MandelbrotArea.Periods.Surgery
