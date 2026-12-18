module

public import MandelbrotArea.SurgeryBlocksCrowd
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
# Short chains of successively earlier precritical points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

@[expose] public def Point (c : ℂ) (n : ℕ) (R : ℝ) :=
  ∃ y, (quad c)^[n] y = 0 ∧ dist y c ≤ R

public lemma Point.mono (h₀ : Point c n R) (b : R ≤ r) : Point c n r := by
  obtain ⟨y,a,l⟩ := h₀
  exact ⟨y,a,l.trans b⟩

@[expose] public def Depths (c : ℂ) (m q : ℕ) (R : ℝ) :=
  ∃ I : Finset ℕ, I.card = q ∧ ∀ i ∈ I, i < m ∧ Point c i R

@[expose] public def Isolated (c : ℂ) (i : ℕ) (R K : ℝ) :=
  ∃ T : ℝ, 0 < T ∧ T ≤ R ∧ Point c i T ∧ ∀ y, Earlier c i y → K*T ≤ dist y c

public theorem chain (k : 1 ≤ K) (q : ℕ) (p : 0 < R) (x : Point c i R) :
    Depths c (i+1) q (K^q*R) ∨ ∃ j ≤ i, Isolated c j (K^q*R) K := by
  induction q generalizing i R with
  | zero => exact Or.inl ⟨∅,rfl,by simp⟩
  | succ q ih =>
    have d : R ≤ K^(q+1)*R := le_mul_of_one_le_left p.le (one_le_pow₀ k)
    by_cases u : ∀ y, Earlier c i y → K*R ≤ dist y c
    · exact Or.inr ⟨i,le_rfl,R,p,d,x,u⟩
    push Not at u
    obtain ⟨y,⟨j,l,h⟩,t⟩ := u
    rw [pow_succ,mul_assoc] at d ⊢
    rcases ih (mul_pos (one_pos.trans_le k) p) (show Point c j (K*R) from ⟨y,h,t.le⟩) with v|v
    · obtain ⟨I,a,b⟩ := v
      have m : i ∉ I := fun g ↦ by have := (b _ g).1;omega
      refine Or.inl ⟨insert i I,by rw [Finset.card_insert_of_notMem m,a],?_⟩
      intro w e
      rcases Finset.mem_insert.mp e with rfl|z
      · exact ⟨by omega,x.mono d⟩
      have u := b w z
      exact ⟨by omega,u.2⟩
    obtain ⟨j',q',t'⟩ := v
    exact Or.inr ⟨j',q'.trans l.le,t'⟩

end Blocks

end
end MandelbrotArea.Periods.Surgery
