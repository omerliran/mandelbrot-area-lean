module

public import MandelbrotArea.RescaleTransfer
public import MandelbrotArea.CuspMultiplier
public import MandelbrotArea.RescaleMarginEdge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A common moving scale for two adjacent pieces of the critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

public structure Nearest (c : ℂ) (R : ℝ) (n : ℕ) (Y : ℂ → ℂ) : Prop where
  pos : 0 < R
  free : clear c R (n+1)
  root : ∃ i ≤ n, Pull c R i Y
  least : ∀ z ∈ zeros c n, dist (Y c) c ≤ dist z c

public theorem nearest (p : 0 < R) (u : clear c R (n+1)) : ∃ Y, Nearest c R n Y := by
  have g : (zeros c n).Nonempty := ⟨0,0,Nat.zero_le _,rfl⟩
  obtain ⟨x,⟨i,l,e⟩,h⟩ := (zeros_finite c n).isCompact.exists_isMinOn g
    (f:=fun z ↦ dist z c) (continuous_id.dist continuous_const).continuousOn
  obtain ⟨Y,v,t⟩ := Punctures.extend u (mem_ball_self p) (l.trans (Nat.le_succ _)) e
  exact ⟨Y,p,u,⟨i,l,v⟩,fun z j ↦ by rw [t];exact h j⟩

namespace Nearest
variable (basis : Nearest c R n Y)
include basis

public lemma ana : AnalyticOnNhd ℂ Y (ball c R) := by
  obtain ⟨_,_,t⟩ := basis.root
  exact t.ana

public lemma nonzero (h : x ∈ ball c R) : Y x - x ≠ 0 := by
  obtain ⟨i,l,t⟩ := basis.root
  exact sub_ne_zero.mpr (t.ne basis.free (Nat.lt_succ_of_le l) _ h)

public lemma member : Y c ∈ zeros c n := by
  obtain ⟨i,l,t⟩ := basis.root
  exact ⟨i,l,t.ends _ (mem_ball_self basis.pos)⟩

public lemma moves (h : x ∈ closedBall c (R/2)) (l : j ≤ n) (s : Pull c R j Z) :
    dist (Y x) x ≤ Punctures.cost 2 1 * dist (Z x) x := by
  have C : Core c R (R/2) (R/2) 2 := ⟨half_pos basis.pos,by linarith,by linarith⟩
  have a := mem_closedBall_self (x:=c) (half_pos basis.pos).le
  obtain ⟨i,k,t⟩ := basis.root
  have U := k.trans (Nat.le_succ n)
  have V := l.trans (Nat.le_succ n)
  by_cases q : Y c = Z c
  · rw [(agreement basis.free (C.inside a) U V t s q).2 (C.inside h)]
    exact le_mul_of_one_le_left dist_nonneg (cost_one le_rfl _)
  have J (y) (z : y ∈ ball c R) : Y y - y ≠ Z y - y := by
    intro e
    exact q ((agreement basis.free z U V t s (sub_left_inj.mp e)).2 (C.inside a))
  have w := (carry (f:=fun y ↦ Y y-y) (g:=fun y ↦ Z y-y) C a h le_rfl
    (basis.ana.fun_sub analyticOnNhd_id) (s.ana.fun_sub analyticOnNhd_id)
    (fun _ e ↦ basis.nonzero e)
    (fun _ e ↦ sub_ne_zero.mpr (s.ne basis.free (Nat.lt_succ_of_le l) _ e)) J).upper
  rw [dist_eq_norm,dist_eq_norm]
  apply w
  rw [one_mul,← dist_eq_norm,← dist_eq_norm]
  exact basis.least _ ⟨j,l,s.ends _ (C.inside a)⟩

end Nearest

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
