module

public import MandelbrotArea.SurgeryBlocksTerminal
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
# Global endpoint control by shorter return segments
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

@[expose] public def Rule (q : ℕ) (ε : ℝ) : Prop :=
  ∀ {c z : ℂ} {J n : ℕ} {r M R : ℝ}, First c J r → n < q*(J+1) →
    0 < M → (∀ i ≤ n, M ≤ ‖dyn c i‖) → (∀ i < n, r ≤ ‖(quad c)^[i] z‖) →
    R ≤ ε*r^2*M →
    ∀ i g, Meet c z n i R g → i = n ∧ dist z c*M ≤ 514*R

namespace Rule
variable (h₀ : Rule q ε)
include h₀

public lemma lift (f : First c J r) (h : n < q*(J+1)) (a : 0 < M)
    (b : ∀ i ≤ n, M ≤ ‖dyn c i‖) (t : ∀ i < n, r ≤ ‖(quad c)^[i] z‖)
    (p : 0 < R) (u : R ≤ ε*r^2*M) : Backward.Inverse c ((quad c)^[n] z) z n R := by
  have o : Outer c z n R := fun i g H ↦ (h₀ f h a b t u i g H).1
  exact o.inverse p

public lemma free (f : First c J r) (h : n < q*(J+1)) (a : 0 < M)
    (b : ∀ i ≤ n, M ≤ ‖dyn c i‖) (t : ∀ i < n, r ≤ ‖(quad c)^[i] z‖)
    (u : R ≤ ε*r^2*M) (v : 514*R < dist z c*M) : Free c z n R :=
  fun i l g G o y ↦ v.not_ge (h₀ f h a b t u i g ⟨l,G,o,y⟩).2

public lemma lower (e : 0 < ε) (l : ε ≤ 1)
    (f : First c J r) (h : n < q*(J+1)) (a : 0 < M)
    (b : ∀ i ≤ n, M ≤ ‖dyn c i‖) (t : ∀ i < n, r ≤ ‖(quad c)^[i] z‖)
    (x : 0 < dist z c) (y : dist z c ≤ r^2) :
    ε*M ≤ 4096*‖mulAt c z n‖ := by
  let R := ε*dist z c*M/1024
  have u : R ≤ ε*r^2*M := by
    apply (div_le_self (by positivity : 0 ≤ ε*dist z c*M) (by norm_num : (1:ℝ) ≤ 1024)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y e.le) a.le
  have d : 514*R < dist z c*M := by
    unfold R
    linarith only [mul_le_of_le_one_left (mul_pos x a).le l,mul_pos x a]
  have F := (h₀.free f h a b t u d).floor (by unfold R;positivity)
  rw [(state _ _ _).2.deriv] at F
  change R ≤ 4*dist z c*‖mulAt c z n‖ at F
  unfold R at F
  apply le_of_mul_le_mul_left _ x
  linarith only [F]

end Rule

end Blocks

end
end MandelbrotArea.Periods.Surgery
