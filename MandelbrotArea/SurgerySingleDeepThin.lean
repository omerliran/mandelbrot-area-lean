module

public import MandelbrotArea.SurgerySingleDeepDuplicate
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
# Only one tiny precritical depth forces first-half clearance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


@[expose] public def Thin (c : ℂ) (H : ↑components) (m : ℕ) (B : ℝ) :=
  ∀ i < m, ∀ j < m, ∀ y z, (quad c)^[i] y = 0 → (quad c)^[j] z = 0 →
    B*dist y c < dist (critical (period H) c) c → B*dist z c < dist (critical (period H) c) c →
      i = j

public lemma Thin.shield (h : Thin c H m B) (s : c ∉ attracting) (b : 1 ≤ B) :
    Shield c H (m/2) (10^126*B) := by
  intro y u
  obtain ⟨i,l,t⟩ := u
  have x := Cascade.positive s (period H-1)
  rw [Nat.sub_add_cancel (period_pos H)] at x
  have v := one_pos.trans_le b
  let r := Real.sqrt (dist (critical (period H) c) c/(10^126*B))
  have p : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have a : (10^126*B)*r^2 = dist (critical (period H) c) c := by
    unfold r
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  by_contra! d
  have w : dist y c ≤ r^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 10^126*B)
    exact d.le.trans_eq a.symm
  have e : B*dist y c < dist (critical (period H) c) c := by
    linarith only [d,mul_nonneg v.le (dist_nonneg (x:=y) (y:=c))]
  have q (z) (k : Earlier c i z) : 10^126*r^2 ≤ dist z c := by
    obtain ⟨j,g,f⟩ := k
    by_contra! k
    have j₀ := h i (by omega) j (by omega) y z t f e
      (by linarith only [a,mul_lt_mul_of_pos_left k v])
    omega
  obtain ⟨z,g,f⟩ := duplicate s p t w q
  have j₀ := h i (by omega) (2*i+1) (by omega) y z t g e
    (by linarith only [a,mul_le_mul_of_nonneg_left f v.le,mul_pos v (sq_pos_of_pos p)])
  omega

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
