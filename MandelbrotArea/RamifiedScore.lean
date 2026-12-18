module

public import MandelbrotArea.RamifiedIsolated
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
# An isolated obstruction controls the distance to its own center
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

public theorem score_bound (α : 0 < A) (β : 1 ≤ B) (v : 0 < ε) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c z : ℂ} {n : ℕ} {H : ↑components},
      InfiniteReturns c → Slow c z n A B → Stops c z n H →
      Only c n ((1+ε)*reach c z n) H → score c H ≤ W := by
  let L := max 1 (64/ε)
  have l : 1 ≤ L := le_max_left _ _
  have w : 64 ≤ ε*L := (div_le_iff₀' v).mp (le_max_right _ _)
  obtain ⟨W,p,k⟩ := shifted α β l
  refine ⟨(max W (Double.cost/ε))^2,by positivity,?_⟩
  intro c z n H s h t o
  let a := (central H).val
  have j := (period_pos H).trans_le t.le
  have m : 0 < dist c a := center_dist_pos s.exceptional_mem.2 _
  have i : dist c a = reach c z n := t.dist_eq
  have y : dist c a < (1+ε)*reach c z n := by
    rw [← i]; linarith only [mul_pos v m]
  apply pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
  rcases lt_or_ge n (2*period H) with b|b
  · obtain ⟨d,g⟩ := segment (dist_pos.mp m) l
    have r : dist c (central H).val + 64*‖d‖ ≤ (1+ε)*reach c z n := by
      change dist c a + 64*‖d‖ ≤ _
      rw [← i,g.length]
      linarith only [mul_le_mul_of_nonneg_right w (norm_nonneg d)]
    obtain ⟨F,q,b,u,x,a₀,h₀,e⟩ := isolated s t h.1 b (i.symm.trans_lt y) o r
    obtain ⟨g',g₁,g₂,g₃,g₄⟩ := k s g j h i.le
    apply le_trans _ (le_max_left _ _)
    rw [jac,x,Nat.add_sub_cancel]
    apply g₄ u h₀
    have g₅ : Pull c (dist c a - ‖d‖/8) (q+1+b) g' := by rwa [u]
    exact match_at a₀ g₅ (by linarith only [y,norm_nonneg d]) (by rwa [g₂]) g₃
  apply le_trans _ (le_max_right _ _)
  have u := double b o y
  rw [← i] at u
  apply (le_div_iff₀ v).mpr
  change dist c a * jac H * ε ≤ _
  change ((1+ε)*dist c a - dist c a)*jac H ≤ _ at u
  linarith only [u]

public theorem competitor (s : InfiniteReturns c) (k : ¬Ample c)
    (α : 0 < A) (β : 1 ≤ B) (v : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z H}, ‖z‖ < δ → Slow c z n A B → Stops c z n H →
      ∃ G : ↑components, G ≠ H ∧ period G ≤ n ∧
        dist c (central G).val < (1+ε)*reach c z n := by
  obtain ⟨W,p,y⟩ := score_bound α β v
  have t : {H | score c H ≤ W}.Finite := not_infinite.mp (fun h ↦ k (infinite_scores p h))
  obtain ⟨δ,r,h⟩ := excludes s t
  refine ⟨δ,r,?_⟩
  intro n z H w m q
  by_contra! e
  apply h ((period_pos H).trans_le q.le) m.1 w q
  refine y s m q (fun G l o ↦ Classical.byContradiction fun g ↦ ?_)
  exact (e G g l).not_gt (by rw [dist_comm];exact mem_ball.mp o)

end
end MandelbrotArea.Periods.Ramified
