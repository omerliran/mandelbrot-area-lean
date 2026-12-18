module

public import MandelbrotArea.SurgeryBlocksMeet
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
# Lifting when every possible meeting is at the starting point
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

@[expose] public def Outer (c z : ℂ) (n : ℕ) (R : ℝ) :=
  ∀ i g, Meet c z n i R g → i = n

public lemma Outer.inverse (h₀ : Outer c z n R) (p : 0 < R) :
    Backward.Inverse c ((quad c)^[n] z) z n R := by
  have H : ∀ k ≤ n, Backward.Inverse c ((quad c)^[n] z) ((quad c)^[n-k] z) k R := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact Backward.trivial_inverse _ p
    | succ k ih =>
      intro t
      obtain ⟨g,G,b⟩ := ih (by omega)
      apply Backward.advance G
      · rw [b,show n-k=n-(k+1)+1 by omega,iterate_succ_apply']
      exact fun v ↦ Nat.ne_of_lt t (h₀ k g ⟨by omega,G,b,v⟩)
  simpa only [Nat.sub_self,iterate_zero_apply] using H n le_rfl

@[expose] public def Before (c z : ℂ) (J n : ℕ) (r : ℝ) :=
  ∀ i, i+J < n → r ≤ ‖(quad c)^[i] z‖

public lemma Before.far (h₀ : Before c z J n r) (p : 0 < r) (u : J ≤ k) (l : k < n) :
    r^2 ≤ dist ((quad c)^[n-k] z) c := by
  rw [show n-k=n-k-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ p.le (h₀ _ (by omega)) _

end Blocks

end
end MandelbrotArea.Periods.Surgery
