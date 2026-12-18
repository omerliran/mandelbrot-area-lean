module

public import MandelbrotArea.SurgeryPreviousShape
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A period-only obstruction from gaps between successive closest distances
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Previous

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}


@[expose] public def Gap (c : ℂ) (n : ℕ) (H : ↑components) (B : ℝ) :=
  ∀ G : ↑components, period G < period H →
    B*dist c (central H).val ≤ times n H * (dist c (central G).val - dist c (central H).val)

public lemma gap_small (s : c ∉ attracting) (p : 0 < B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      10^22 ≤ times n H → ∃ G : ↑components, period G < period H ∧
        times n H * dist (central G).val (central H).val < B*dist c (central H).val := by
  obtain ⟨A,a,w⟩ := old
  have l := one_pos.trans_le a
  filter_upwards [Parabola.obstruction s (show 0 < A/B by positivity) f] with n h H y k
  obtain ⟨G,j,v⟩ := w s y k
  refine ⟨G,j,?_⟩
  have q := h H y
  rw [div_mul_eq_mul_div,div_lt_iff₀ p] at q
  apply lt_of_mul_lt_mul_right _ (jac_pos H).le
  linarith only [q,mul_lt_mul_of_pos_left v (one_pos.trans_le (times_one y.1))]

public theorem coverage (s : c ∉ attracting) (p : 0 < B)
    (w : ∃ᶠ n in atTop, ∃ H : ↑components, Cluster.Nearest c n H ∧
      10^22 ≤ times n H ∧ Gap c n H B) : Ample c := by
  by_contra h
  obtain ⟨n,⟨H,y,k,v⟩,g⟩ := (w.and_eventually (gap_small s p h)).exists
  obtain ⟨G,j,a⟩ := g H y k
  linarith only [a,v G j,mul_le_mul_of_nonneg_left
    (dist_triangle_right c (central G).val (central H).val) (times_nonneg n H)]

public theorem obstruction (s : c ∉ attracting) (p : 0 < B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      10^22 ≤ times n H → ¬ Gap c n H B := by
  by_contra! h
  exact f (coverage s p h)

end Previous

end
end MandelbrotArea.Periods.Surgery
