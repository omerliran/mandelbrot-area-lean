module

public import MandelbrotArea.ShapeMass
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
Control of individual radial limits uniform in the point on the circle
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def localShare (H : ↑components) (k : ℕ) (w : ℂ) : ℝ :=
  if w^k = -1 then localArea H k / k else 0

public lemma localShare_le (H : ↑components) (k : ℕ) (w : ℂ) :
    0 ≤ localShare H k w ∧ localShare H k w ≤ localArea H k := by
  have p : 0 ≤ localArea H k := measureReal_nonneg
  rw [localShare]
  split
  · rename_i h
    exact ⟨div_nonneg p (by positivity),div_le_self p (by exact_mod_cast order_pos h)⟩
  · exact ⟨le_rfl,p⟩

public lemma localShare_sum (H : ↑components) (w : ℂ) : Summable (fun k ↦ localShare H k w) :=
  (local_sum H).1.summable.of_nonneg_of_le (fun k ↦ (localShare_le H k w).1)
    (fun k ↦ (localShare_le H k w).2)

@[expose] public def errorSum (H : ↑components) :=
  ∑' k, |localArea H k - Periods.area k| / k

public lemma error_sum (H : ↑components) :
    Summable (fun k ↦ |localArea H k - Periods.area k| / k) := by
  apply ((local_sum H).1.summable.sub area_sum).abs.of_nonneg_of_le
  · exact fun _ ↦ div_nonneg (abs_nonneg _) (by positivity)
  intro n
  rcases n.eq_zero_or_pos with rfl|h
  · simp
  exact div_le_self (abs_nonneg _) (by exact_mod_cast h)

public lemma weight_error (H : ↑components) (w : ℂ) :
    |(∑' k, localShare H k w) - atom w| ≤ errorSum H := by
  have f := localShare_sum H w
  have g := shares_summable w
  rw [atom,← f.tsum_sub g,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (f.sub g).norm).trans
    (Summable.tsum_le_tsum ?_ (f.sub g).norm (error_sum H))
  intro k
  simp only [Real.norm_eq_abs,localShare,Periods.share]
  split
  · rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · simp only [sub_zero,abs_zero]
    exact div_nonneg (abs_nonneg _) (by positivity)

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
