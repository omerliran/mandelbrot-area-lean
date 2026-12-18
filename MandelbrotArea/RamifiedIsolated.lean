module

public import MandelbrotArea.RamifiedCompact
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
# A lone center on a slightly larger disk supplies the final regular branch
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

@[expose] public def Only (c : ℂ) (n : ℕ) (R : ℝ) (H : ↑components) :=
  ∀ G : ↑components, period G ≤ n → (central G).val ∈ ball c R → G = H

public lemma isolated (s : InfiniteReturns c) (t : Stops c z n H) (e : (quad c)^[n] z = 0)
    (h : n < 2*period H) (l : reach c z n < R) (o : Only c n R H)
    (k : dist c (central H).val + r ≤ R) :
    ∃ (F : ℂ → ℂ) (q b : ℕ), q+1+b = n ∧ period H = q+1 ∧
      Pull c R q F ∧ Single (central H) r q b F ∧ F c = (quad c)^[b+1] z := by
  have p := (period_pos H).trans_le t.le
  have v := positive s p e
  have x : Route.Collision c z n R :=
    not_not.mp (mt (Route.continues_iff (v.trans l) e).mpr (fails p l))
  obtain ⟨j,q,F,a,d,u,y,w,m,b⟩ := x
  obtain ⟨a',i⟩ := uniqueness h o m (by omega : q < n) (Marked.first_hit y m b).hit
  subst a
  have g : ball (central H).val r ⊆ ball c R :=
    ball_subset_ball' (by rwa [dist_comm,add_comm])
  refine ⟨F,q,j-1,by omega,i.symm,y,⟨Route.restrict y g,b,?_⟩,by rwa [Nat.sub_add_cancel d]⟩
  intro z v i l r
  have j' := y.ends _ (g v)
  rw [r,stage] at j'
  obtain ⟨k,h⟩ := uniqueness h o (g v) (by omega : i+q < n) j'
  exact ⟨by omega,k.symm⟩

public lemma double (v : 2 * period H ≤ n) (o : Only c n R H)
    (l : dist c (central H).val < R) :
    (R - dist c (central H).val)*jac H ≤ Double.cost := by
  apply Double.Spaced.bound _ (sub_pos.mpr l)
  intro G h
  by_contra! b
  have p := period_pos H
  have m : (central G).val ∈ ball c R := mem_ball.mpr
    ((dist_triangle _ (central H).val _).trans_lt (by
      rw [dist_comm (central H).val c]
      linarith only [b]))
  have g : period G ≤ n := by rcases h with k|k <;> omega
  have e := congrArg period (o G g m)
  rcases h with k|k <;> omega

end
end MandelbrotArea.Periods.Ramified
