module

public import MandelbrotArea.SurgeryOneBranchOrbit
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# The original center cost from one bounded return ratio and an orbit test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem estimate (p : 0 < δ) (a : 0 < A) (b : 1 ≤ B) (k : 1 ≤ K)
    (w : 0 < C) : ∃ M : ℝ, 0 < M ∧ ∀ {c H m}, c ∉ attracting → Stage c H m δ →
      Bound c H m δ K C → OrbitTest c H m B → Low c A (period H+m) →
      dist c (central H).val * jac H ≤ M := by
  obtain ⟨L,l,u⟩ := separation p w k
  obtain ⟨n,f⟩ := bunch p w (one_pos.trans_le k)
  have y := one_pos.trans_le b
  have z := one_pos.trans_le l
  let T := 1024*B*L^2
  have x : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) b) (one_le_pow₀ l)
  have o := one_pos.trans_le x
  obtain ⟨M,g,v⟩ := equal_estimate n (show 0 < δ/4 by positivity)
    (show 0 < 4096*A*T by positivity)
  refine ⟨M,g,?_⟩
  intro c H m s U₀ d t h
  apply v s (f s U₀ d)
  have q := Cascade.positive s (period H-1)
  rw [Nat.sub_add_cancel (period_pos H)] at q
  have S := orbit (m:=m) q l b t (u s U₀ d)
  have j := S.derivative s a (div_pos q o) h (div_le_self q.le x)
  rw [div_mul_eq_mul_div,div_le_iff₀ o] at j
  apply le_of_mul_le_mul_left _ q
  linarith only [j]

public theorem test (s : c ∈ exceptional) (p : 0 < δ) (u : δ ≤ 1) (a : 0 < A)
    (b : 1 ≤ B) (k : 1 ≤ K) (q : ℕ)
    (w : ∃ᶠ i in atTop, ∃ (H : ↑components) (m : ℕ), period H = i ∧ Low c A (i+m) ∧
      Stage c H m δ ∧ Comparable c H m δ K q ∧ OrbitTest c H m B) : Ample c := by
  obtain ⟨C,v,F⟩ := bounded q p u k
  obtain ⟨M,j,h⟩ := estimate p a b k (one_pos.trans_le v)
  apply Parabola.coverage s.2 j (w.mono ?_)
  rintro i ⟨H,m,rfl,t,U₀,f,y⟩
  exact ⟨H,U₀.first,(h s.2 U₀ (F s.2 U₀ f) y t).trans
    (le_mul_of_one_le_right j.le (Crowd.times_one U₀.first.1))⟩

end OneBranch

end
end MandelbrotArea.Periods.Surgery
