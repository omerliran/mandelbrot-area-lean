module

public import MandelbrotArea.SurgerySingleDeepPairCoverage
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
# Critical visits separated by a prescribed number of iterates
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


variable {J : ℕ}

public structure First (c : ℂ) (J : ℕ) (r : ℝ) : Prop where
  outside : c ∉ attracting
  pos : 0 < r
  roots : ∀ y, Earlier c J y → 10^126*r^2 ≤ dist y c

namespace First
variable (h₀ : First c J r)
include h₀

public lemma half : First c J (r/2) := by
  refine ⟨h₀.outside,half_pos h₀.pos,fun y e ↦ ?_⟩
  linarith only [h₀.roots y e,sq_nonneg r]

public lemma mono (p : 0 < R) (v : R ≤ r) : First c J R :=
  ⟨h₀.outside,p,fun y e ↦ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le v 2)
    (by norm_num)).trans (h₀.roots y e)⟩

public lemma early (v : j < J) : 32*r ≤ ‖critical j c‖ :=
  earlier_clear h₀.outside h₀.pos h₀.roots v

public lemma near (v : j < J) (u : dist z c ≤ r^2) : r ≤ ‖(quad c)^[j] z‖ :=
  disk_clear h₀.outside h₀.pos h₀.roots u v

public lemma before (e : dist (critical j c) c ≤ (r/2)^2) (l : j ≠ 0) : J < j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l
  by_contra! t
  rw [Gap.square_distance] at e
  linarith only [pow_le_pow_left₀ (by have := h₀.pos; positivity) (h₀.early t) 2,
    e,sq_pos_of_pos h₀.pos]

end First

public structure Last (c : ℂ) (i ℓ k : ℕ) (r : ℝ) : Prop where
  time : ℓ + k = i
  close : dist (critical ℓ c) c ≤ (r/2)^2
  other : ∀ j < k, r/2 ≤ ‖(quad c)^[j] (critical ℓ c)‖

end Blocks

end
end MandelbrotArea.Periods.Surgery
