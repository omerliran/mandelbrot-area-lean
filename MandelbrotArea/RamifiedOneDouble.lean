module

public import MandelbrotArea.RamifiedDoubling
public import MandelbrotArea.RamifiedOffset
import Ray.Analytic.Log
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
# A double-period center forced by a single analytic branch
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

open Complex (exp)
open MandelbrotArea.LevelLog

public lemma level_one (s : AnalyticOnNhd ℂ g (closedBall a r)) (p : 0 < r)
    (e : exp (g a) = 1)
    (h : ∀ x ∈ closedBall a r, exp (g x) = 1 → 0 < ‖deriv g x‖ → a = x) :
    r * ‖deriv g a‖ < 163840 := by
  have b := real_zero e
  obtain ⟨z,d,M,v⟩ := peak s p b
  have j := v.top _ ⟨mem_closedBall_self p.le,b⟩
  rw [dist_self,sub_zero] at j
  refine lt_of_le_of_lt j ?_
  by_contra! k
  obtain ⟨x,y,t,u,n⟩ := v.contacts k
  have l := half_pos (v.slope (by linarith only [k]))
  exact n ((h _ (v.contact_level k t).1.1 t.value (l.trans_le t.slope)).symm.trans
    (h _ (v.contact_level k u).1.1 u.value (l.trans_le u.slope)))

@[expose] public def singleCost := 655360 / Marked.windowRadius 1

public lemma singleCost_pos : 0 < singleCost := by
  have := Marked.window_pos (R := 1) one_pos
  unfold singleCost
  positivity

public theorem single_double (s : Marked.Based a R q f)
    (t : singleCost ≤ R * ‖centerDerivative a q‖) :
    ∃ H : ↑components, period H = 2*(q+1) ∧ (central H).val ∈ ball a R ∧
      critical (q+1) (central H).val = f (central H).val := by
  have p := Marked.window_pos s.pos
  have u := mem_ball_self (x := a) s.pos
  have h := (Marked.first_hit s.pull u s.base).hit
  have b : closedBall a (Marked.windowRadius R/2) ⊆ ball a (Marked.windowRadius R) :=
    closedBall_subset_ball (half_lt_self p)
  have y : AnalyticOnNhd ℂ (second q f) (ball a R) := fun _ ↦ second_analytic s.pull
  by_contra! w
  obtain ⟨g,d,_,l⟩ := y.exists_log (by
    intro x v j
    obtain ⟨G,rfl,r⟩ := exact_double s.pull v j
    have o := second_factor s.pull v
    rw [j,mul_zero,eq_comm,sub_eq_zero] at o
    exact w _ r v o)
  have g₀ (x) (v : x ∈ ball a R) := (l _ v).symm
  have e : exp (g a) = 1 := (g₀ _ u).trans ((second_hit s.pull u).mpr h)
  have v := b.trans (Marked.window_sub s.pos)
  have j : Marked.windowRadius R/2 * ‖deriv g a‖ < 163840 := by
    refine level_one (d.mono v) (half_pos p) e ?_
    intro x x' i k
    refine s.unique (b x') (regular_second s.pull (v x') ((l _ (v x')).trans i) ?_)
    rwa [log_deriv d g₀ (v x') i]
  have o := Marked.window_pos (R := 1) one_pos
  rw [singleCost,div_le_iff₀' o,← second_slope s.pull u s.base h,log_deriv d g₀ u e,
    norm_mul,Complex.norm_two] at t
  rw [window_factor] at j
  linarith only [j,t]

end
end MandelbrotArea.Periods.Ramified
