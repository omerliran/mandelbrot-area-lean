module

public import MandelbrotArea.LandingCentral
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
# Approach from a different label at every small renormalization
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

open Renorm.Envelope
variable {U V : Set ℂ}

/-- At a specified postcritical point a critical value with a different label
and an earlier index lies within the indicated tolerance. -/
@[expose] public def Crowded (c : ℂ) (q : ℕ) (U : Set ℂ) (x : ℂ) (ε : ℝ) :=
  ∃ i n : ℕ, i < n ∧ n < q ∧ x ∈ tile c q U ((n+1)%q) ∧
    critical i c ∈ tile c q U ((i+1)%q) ∧ x ∉ tile c q U ((i+1)%q) ∧
    dist (critical i c) x < ε

namespace Flat
variable (a : Flat c)

public theorem crowd (s : InfiniteReturns c) (j : ℤ) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q U V R}, Level c q U V → Multiples c q R →
      R < ‖a.mark j‖ → Crowded c q U (a.mark (j+1)) (C*R^p) := by
  obtain ⟨r,m,h⟩ := a.decay p
  have v := a.positive j
  refine ⟨9/(a.weight j*r^p),by positivity,?_⟩
  intro q U V R t b d
  obtain ⟨n,f,g,k,x⟩ := a.earlier s t b j d
  obtain ⟨i,l,e⟩ := a.near s j f
  refine ⟨i,n,l,g,x.2,?_,different_label s t x i l g,?_⟩
  · rw [← zero_start]
    exact t.visit _
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  have u := (h (j-n)).trans (pow_le_pow_left₀ (norm_nonneg _) k p)
  linarith only [mul_lt_mul_of_pos_right e (pow_pos m p),u]

public theorem rapid (s : InfiniteReturns c) (j : ℤ) (p : ℕ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q U V R}, Level c q U V → Multiples c q R →
      R < δ → Crowded c q U (a.mark (j+1)) (ε*R^p) := by
  obtain ⟨C,m,b⟩ := a.crowd s j (p+1)
  refine ⟨min ‖a.mark j‖ (ε/C),lt_min (a.positive_of _ (a.positive _)) (by positivity),?_⟩
  intro q U V R t h d
  obtain ⟨k,u⟩ := lt_min_iff.mp d
  obtain ⟨i,n,l,r,f,g,w,a⟩ := b t h k
  refine ⟨i,n,l,r,f,g,w,a.trans_le ?_⟩
  have x : 0 ≤ R := (norm_nonneg _).trans (h 0 (dvd_zero _))
  rw [pow_succ,mul_comm (R^p),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [(lt_div_iff₀ m).mp u]) (pow_nonneg x _)

public lemma peak_location : 2 * ‖a.mark 0‖ ≤ 1 ∧ 1 ≤ 2 * ‖a.mark 1‖ := by
  have t := a.step (-1)
  norm_num [a.peak] at t
  have w := a.step 0
  rw [zero_add,a.peak] at w
  exact ⟨t ▸ (a.interval (-1)).2,w.trans_le
    (mul_le_of_le_one_right (by positivity) (a.interval 1).2)⟩

end Flat

end Landing

end
end MandelbrotArea.Periods.Ramified
