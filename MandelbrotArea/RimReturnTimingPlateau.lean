module

public import MandelbrotArea.RimReturnTimingTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Polynomial timing either propagates or selects an earlier slow interval
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Timing
open Surgery.VariableDisk QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {N J : ℕ} {ξ ω δ γ σ θ μ ρ : ℝ}

@[expose] public def Plateau (c : ℂ) (i : ℕ) (B A : ℝ) : Prop :=
  ∀ j : ℕ, (j:ℝ)+1 ≤ B*((i:ℝ)+1) → ‖critical i c‖ ≤ A*‖critical j c‖

public lemma Tail.duration (h : Tail c p n l i) (s : c ∉ attracting)
    (e : Strict c l) (d : Contacts.Deep c n 1)
    (b : 0 ≤ B) (u : ¬ Pace c n (B*((l:ℝ)+1)) p) :
    B*((i:ℝ)+1) < n := by
  by_contra! x
  apply u (h.promote s e b _)
  have y : ‖critical n c‖ ≤ ‖critical i c‖ := by simpa using d i h.2.1
  unfold watch
  rw [← mul_assoc]
  exact mul_le_mul x (pow_le_pow_left₀ (norm_nonneg _) y p) (by positivity) (by positivity)

public lemma Tail.plateau (h : Tail c p n l i) (s : c ∉ attracting)
    (e : Strict c l) (a : 1 ≤ A) (b : B ≤ A^p) (v : p ≠ 0)
    (t : B*((i:ℝ)+1) ≤ n) : Plateau c i B A := by
  intro j d
  have P : 0 < A := zero_lt_one.trans_le a
  rcases lt_or_ge j i with x|x
  · exact (h.strict s e j x).le.trans (le_mul_of_one_le_left (norm_nonneg _) a)
  have r : (j:ℝ) < n := by linarith only [d,t]
  have w := h.2.2 j (h.1.trans x) (by exact_mod_cast r)
  unfold watch at w
  by_contra! y
  apply w.not_gt
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ y (by positivity) v) (by positivity : 0 < (i:ℝ)+1))
  rw [mul_pow,← mul_assoc,mul_comm _ (A^p)]
  exact mul_le_mul_of_nonneg_right (d.trans
    (mul_le_mul_of_nonneg_right b (by positivity))) (by positivity)

@[expose] public def Cadence (c : ℂ) (n l : ℕ) (B A : ℝ) : Prop :=
  ∀ i : ℕ, l ≤ i → Strict c i → B*((i:ℝ)+1) < n → ¬ Plateau c i B A

public lemma Cadence.pace (s : c ∉ attracting) (e : Strict c l)
    (a : 1 ≤ A) (t : 1 ≤ B) (b : B ≤ A^p) (v : p ≠ 0)
    (d : Contacts.Deep c n 1) (y : l < n) (k : Cadence c n l B A) :
    Pace c n (B*((l:ℝ)+1)) p := by
  by_contra u
  obtain ⟨i,h⟩ := tail c p y
  have w := h.duration s e d (zero_lt_one.trans_le t).le u
  exact k i h.1 (h.strict s e) w (h.plateau s e a b v w.le)

end Timing

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
