module

public import MandelbrotArea.SurgeryCascadeGain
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
# Every late gain forces a nearby earlier dynamical preimage of zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


public lemma clear (s : c ∉ attracting) (u : 0 < d)
    (h : ∀ z, Earlier c m z → 10^126*d ≤ dist z c)
    (a : dist (critical p c) c ≤ d) :
    Separated c p m d := by
  have q := Real.sqrt_pos_of_pos u
  have e := Real.sq_sqrt u.le
  have v (z) (k : Earlier c m z) : 10^126*Real.sqrt d ^ 2 ≤ dist z c := by
    rw [e]
    exact h _ k
  refine ⟨?_,?_⟩
  · intro i j
    have l := earlier_clear s q v j
    exact e.ge.trans (pow_le_pow_left₀ q.le (by linarith only [l,q]) _)
  intro i j
  exact e.ge.trans (pow_le_pow_left₀ q.le (disk_clear s q v (a.trans_eq e.symm) j) _)

public theorem root (a : 1 ≤ A) (e : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ m, Low c A (n+1+m) →
        ∃ z, Earlier c m z ∧ dist z c < K*dist (critical (n+1) c) c := by
  obtain ⟨K,k,t⟩ := gain a e
  have l := one_pos.trans_le k
  refine ⟨10^126*K,by positivity,?_⟩
  intro c s y
  filter_upwards [t s y] with n f
  intro v m h
  by_contra! j
  apply f v m h
  have q := positive s.2 n
  exact clear s.2 (mul_pos l q) (fun z u ↦ by rw [← mul_assoc]; exact j z u)
    (le_mul_of_one_le_left q.le k)

end Cascade

end
end MandelbrotArea.Periods.Surgery
