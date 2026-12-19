module

public import MandelbrotArea.RimReturnTimingMinimum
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
# Starting the minimization at any previous strict minimum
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

@[expose] public def Strict (c : ℂ) (i : ℕ) : Prop :=
  ∀ j < i, ‖critical i c‖ < ‖critical j c‖

@[expose] public def Tail (c : ℂ) (p n l i : ℕ) : Prop :=
  l ≤ i ∧ i < n ∧ ∀ j, l ≤ j → j < n → watch c p i ≤ watch c p j

public lemma tail (c : ℂ) (p : ℕ) (a : l < n) : ∃ i, Tail c p n l i := by
  let I := (Finset.range n).filter fun j ↦ l ≤ j
  obtain ⟨i,m,u⟩ := Finset.exists_min_image I (watch c p)
    ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a,le_rfl⟩⟩
  obtain ⟨t,y⟩ := Finset.mem_filter.mp m
  exact ⟨i,y,Finset.mem_range.mp t,fun j e h ↦ u j
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,e⟩)⟩

public lemma Tail.strict (h : Tail c p n l i) (s : c ∉ attracting) (e : Strict c l) :
    Strict c i := by
  have u (k) (a : l ≤ k) (b : k < i) : ‖critical i c‖ < ‖critical k c‖ := by
    by_contra! y
    have t := norm_pos_iff.mpr (LocalSize.no_zero s i)
    have v : (k:ℝ) < i := by exact_mod_cast b
    apply (h.2.2 _ a (b.trans h.2.1)).not_gt
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) y p)
      (by positivity : 0 ≤ (k:ℝ)+1)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [v]) (pow_pos t p))
  intro j d
  rcases lt_or_ge j l with x|x
  · rcases h.1.eq_or_lt with g|g
    · rw [← g];exact e j x
    exact (u l le_rfl g).trans (e j x)
  exact u j x d

public lemma Tail.price (h : Tail c p n l i) (e : Strict c l)
    (t : j < n) : watch c p i ≤ ((l:ℝ)+1)*watch c p j := by
  rcases lt_or_ge j l with x|x
  · apply (h.2.2 l le_rfl (h.1.trans_lt h.2.1)).trans
    unfold watch
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (e j x).le p).trans
        (le_mul_of_one_le_left (by positivity) (by simp))) (by positivity)
  exact (h.2.2 j x t).trans (le_mul_of_one_le_left (by unfold watch;positivity) (by simp))

public lemma Tail.promote (s : c ∉ attracting) (h : Tail c p n l i) (e : Strict c l)
    (b : 0 ≤ B) (u : (n:ℝ)*‖critical n c‖^p ≤ B*watch c p i) :
    Pace c n (B*((l:ℝ)+1)) p := by
  apply (pace_iff s p).mpr
  intro j t
  rw [mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_left (h.price e t) b)

public lemma Tail.pace (s : c ∉ attracting) (h : Tail c p n l i) (e : Strict c l) :
    Pace c i ((l:ℝ)+1) p := by
  apply (pace_iff s p).mpr
  intro j v
  apply le_trans _ (h.price e (v.trans h.2.1))
  exact mul_le_mul_of_nonneg_right (by linarith : (i:ℝ) ≤ (i:ℝ)+1) (by positivity)

end Timing

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
