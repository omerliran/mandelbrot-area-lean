module

public import MandelbrotArea.SurgeryYoungerTail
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
# Uniform derivative transfer from two records through the omitted interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


@[expose] public def Comparison (c : ℂ) (C : ℝ) (p m : ℕ) :=
  ∀ i ≤ m, ‖dyn c (p+m)‖ ≤ C * ‖dyn c i‖

public lemma comparison (v : Low c C (p+m)) : Comparison c C p m :=
  fun _ j ↦ v _ (j.trans (Nat.le_add_left _ _))

public lemma transfer (s : c ∉ attracting) (q : 0 < σ) (v : 0 < C)
    (w : Comparison c C p m)
    (k : ∃ j ≤ m, σ * ‖dyn c j‖ ≤ 576*‖deriv ((quad c)^[m]) (critical p c)‖) :
    ‖dyn c p‖ ≤ 576*C/σ := by
  obtain ⟨j,a,b⟩ := k
  have f := w j a
  rw [add_comm p m,dyn_add,norm_mul] at f
  have t : deriv ((quad c)^[m]) (critical p c) ≠ 0 := by
    intro h
    exact (no_short_of_out s (m+p)).nonzero (by rw [dyn_add,h,zero_mul])
  rw [le_div_iff₀ q]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr t)
  linarith only [mul_le_mul_of_nonneg_left b v.le,mul_le_mul_of_nonneg_left f q.le]

public theorem bounded (L : ℝ) (a : 1 ≤ A) (p : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c R n m}, c ∉ attracting → Window c R L n m →
      Low c A m → Comparison c C (n+1) m → ‖dyn c (n+1)‖ ≤ B := by
  obtain ⟨σ,q,v⟩ := lower A L a
  refine ⟨max C (576*C/σ),lt_max_of_lt_left p,?_⟩
  rintro c R n (_|m) s h j w
  · have k := w 0 le_rfl
    rw [Nat.add_zero,show dyn c 0 = 1 from rfl,norm_one,mul_one] at k
    exact k.trans (le_max_left _ _)
  exact (transfer s q p w (v s h j)).trans (le_max_right _ _)

end Younger

end
end MandelbrotArea.Periods.Surgery
