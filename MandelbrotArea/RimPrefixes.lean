module

public import MandelbrotArea.RimClearance
public import MandelbrotArea.FirstVisitLoss
public import MandelbrotArea.PhysicalGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every prefix obeys the same two scale bounds
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

namespace ClearDisk

variable (h : ClearDisk c n r)
include h

public lemma injective (l : j ≤ n) : InjOn ((quad c)^[j]) (ball c r) := by
  intro x u y v e
  apply h.inj u v
  rw [← Nat.sub_add_cancel l,iterate_add_apply,e,iterate_add_apply]

public lemma slope (l : j ≤ n) : r * ‖dyn c j‖ ≤ 4 * ‖critical j c‖ := by
  have b : r * ‖deriv ((quad c)^[j]) c‖ / 4 ≤ ‖critical j c‖ := by
    by_contra! e
    rw [critical_eq,← dist_zero_left] at e
    obtain ⟨x,u,k⟩ := koebe_quarter' ((iterate_entire c j).mono (subset_univ _))
      (h.injective l) (mem_ball.mpr e)
    exact h.avoids j l x u k
  rw [(state _ _ _).2.deriv] at b
  change r * ‖dyn c j‖ / 4 ≤ _ at b
  linarith only [b]

public lemma orbit (l : j ≤ n) (u : z ∈ closedBall c (r/16)) :
    dist ((quad c)^[j] z) (critical j c) ≤ ‖critical j c‖ / 2 := by
  have b := (Visits.physical_growth (z:=z) ((iterate_entire c j).mono (subset_univ _))
    (h.injective l) (by linarith only [mem_closedBall.mp u,h.pos])).1
  rw [(state _ _ _).2.deriv,← critical_eq] at b
  change _ ≤ 2 * dist z c * ‖dyn c j‖ at b
  linarith only [b,h.slope l,mul_le_mul_of_nonneg_right (mem_closedBall.mp u) (norm_nonneg (dyn c j))]

public lemma size (s : InfiniteReturns c) (l : j ≤ n) : r < 36 * ‖critical j c‖^2 := by
  by_contra! e
  apply Visits.no_trap s.exceptional_mem.1 (value_boundary s)
    (div_pos h.pos (show (0:ℝ) < 16 by norm_num)) (Nat.succ_pos j)
  intro z u
  have v := h.orbit l u
  rw [dist_eq_norm] at v
  have k : ‖(quad c)^[j] z‖ ≤ 3/2 * ‖critical j c‖ := by
    linarith only [v,norm_sub_norm_le ((quad c)^[j] z) (critical j c)]
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  linarith only [e,pow_le_pow_left₀ (norm_nonneg _) k 2]

end ClearDisk

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
