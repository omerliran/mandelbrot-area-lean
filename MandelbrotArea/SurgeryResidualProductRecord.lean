module

public import MandelbrotArea.SurgeryResidualProductSuffix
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
# A local derivative record provides the prefix injectivity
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

@[expose] public def Record (c : ℂ) (m : ℕ) (d A T : ℝ) :=
  ∀ i ≤ m, dist (critical i c) (critical m c) ≤ T*(d*‖dyn c m‖) →
    ‖dyn c m‖ ≤ A*‖dyn c i‖

@[expose] public def Budget (c : ℂ) (n : ℕ) (K d : ℝ) :=
  ∀ y ∈ zeros c n, d ≤ K*dist y c

public lemma Budget.early (b : Budget c n K d) (s : c ∉ attracting)
    (k : 1 ≤ K) (j : ℓ ≤ n) :
    d ≤ K*Span.scaleCost*‖critical ℓ c‖^2 := by
  obtain ⟨y,⟨i,l,e⟩,w⟩ := Span.first_root s ℓ
  rw [mul_assoc]
  exact (b y ⟨i,l.trans j,e⟩).trans (mul_le_mul_of_nonneg_left w (zero_le_one.trans k))

public lemma Record.allowed (h : Record c m d A T) (s : c ∉ attracting)
    (b : Budget c n K d) (l : m ≤ n) (k : 1 ≤ K) (p : 0 < A) :
    Allowed c ((quad c)^[m] c) m (1/(K*Span.scaleCost*A)*d*‖dyn c m‖) (T*(d*‖dyn c m‖)) := by
  intro i j r e
  have u := one_pos.trans_le k
  have t := one_pos.trans_le Span.scale_one
  rw [← critical_eq] at e
  rw [mul_assoc,one_div,inv_mul_le_iff₀ (by positivity)]
  have z := mul_le_mul (b.early s k (by omega : j ≤ n)) (h i (by omega) e)
    (norm_nonneg _) (by positivity)
  exact z.trans_eq (by ring)

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
