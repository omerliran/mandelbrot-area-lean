module

public import MandelbrotArea.SurgerySingleDeepRoot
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
# Lifting an orbit when the inverse avoids the critical value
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


@[expose] public def Free (c z : ℂ) (n : ℕ) (R : ℝ) :=
  ∀ k ≤ n, ∀ g, Pullback c ((quad c)^[n] z) k R g → g 0 = (quad c)^[n-k] z →
    c ∉ g '' disk

namespace Free
variable (a₀ : Free c z n R)
include a₀

public lemma inverse (p : 0 < R) :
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
      apply Backward.advance G _ (a₀ k (by omega) g G b)
      rw [b,show n-k=n-(k+1)+1 by omega,iterate_succ_apply']
  simpa only [Nat.sub_self,iterate_zero_apply] using H n le_rfl

public lemma floor (p : 0 < R) :
    R ≤ 4*dist z c*‖deriv ((quad c)^[n]) z‖ := by
  by_contra! t
  have k : 4*dist ((quad c)^[n-n] z) c*‖deriv ((quad c)^[n]) ((quad c)^[n-n] z)‖ < R := by
    rwa [Nat.sub_self,iterate_zero_apply]
  obtain ⟨i,l,g,G,b,v⟩ := moving_block p le_rfl k
  exact a₀ i l g G b v

end Free

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
