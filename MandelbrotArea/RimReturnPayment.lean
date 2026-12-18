module

public import MandelbrotArea.RimReturnWindow
public import MandelbrotArea.CentralVisit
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
# Two derivative bounds for the width lost at one stop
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Stop
variable (st : Stop c S n i d g)
include st

/-- A large loss of radius cannot occur at a tiny derivative. -/
public theorem forward (s : InfiniteReturns c) (a : Contraction.First c R τ n S)
    (p : R ≤ d) :
    d - ‖critical i c‖ ≤ 4*d^2*‖dyn c i‖ := by
  have x := a.pos.trans_le p
  have k : CentralInverse c i d (branch d g) := ⟨x,st.analytic x,fun _ m ↦ st.solve x m⟩
  have e := sub_pos.mpr (st.position a p)
  have b : ball (critical i c) (d - ‖critical i c‖) ⊆ ball 0 d :=
    ball_subset_ball' (by rw [dist_zero_right];linarith)
  have f := congrArg norm (k.derivative (b (mem_ball_self e)))
  rw [st.at_hit x,norm_mul,norm_one] at f
  change ‖dyn c i‖ * _ = 1 at f
  by_contra! u
  have m : d^2 < (d-‖critical i c‖)*‖deriv (branch d g) (critical i c)‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c i))
    linarith only [u,congrArg ((d-‖critical i c‖)*·) f]
  have y := koebe_quarter' (k.ana.mono b) (k.inj.mono b)
  rw [st.at_hit x] at y
  apply Visits.no_trap s.exceptional_mem.1 (value_boundary s) (sq_pos_of_pos x) (Nat.succ_pos i)
  intro z m₀
  obtain ⟨w,h,rfl⟩ := y (closedBall_subset_ball m m₀)
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',k.inv _ (b h),quad,
    add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (b h)).le 2

/-- The other estimate penalizes large derivatives. -/
public theorem backward (a : Contraction.First c R τ n S) (u : τ ≤ 1/8)
    (p : R ≤ d) (l : d ≤ L*R) (h : R ≤ d*r) (m : 0 ≤ r) (v : r < 1) :
    (d - ‖critical i c‖) * ‖dyn c i‖ ≤ 10*L^2/((1-r)^2*τ) := by
  have y := a.pos.trans_le p
  have t := a.rate
  have e := sub_pos.mpr v
  obtain ⟨x,b,z⟩ := spread a u st.le
  obtain ⟨w,_,f,E⟩ := st.near a p b
  obtain ⟨u₀,q,s⟩ := st.hit
  have D := st.chart.slope q
  have d₀ : deriv (linear d) u₀ = (d:ℂ) := by
    change deriv (fun a : ℂ ↦ (d:ℂ)*a) u₀ = (d:ℂ)
    simpa only [mul_one] using ((hasDerivAt_id' u₀).const_mul (d:ℂ)).deriv
  rw [s,d₀,Complex.norm_real,Real.norm_of_nonneg y.le] at D
  change ‖dyn c i‖ * _ = d at D
  have H := small_move st.chart.source v (le_of_mul_le_mul_left (E.le.trans h) y)
  rw [f] at H
  have o := mem_ball_zero_iff.mp q
  obtain ⟨A,B⟩ := Univalent.reverse_growth st.chart.source.ana st.chart.source.inj o
  rw [s,← dist_eq_norm] at A
  have U : (1-‖u₀‖)*((1-r)^2*(τ*R^2)) ≤ 10*‖deriv g u₀‖ := by
    have T : (1-r)^2*(τ*R^2) ≤ ‖deriv g 0‖ + dist (g 0) c := by
      have W := z.le.trans (dist_triangle x (g 0) c)
      have V : (1-r)^2 ≤ 1 := by nlinarith only [v,m]
      linarith only [H,mul_le_mul_of_nonneg_left W (sq_nonneg (1-r)),
        mul_le_mul_of_nonneg_right V (dist_nonneg (x:=g 0) (y:=c))]
    linarith only [A,B,mul_le_mul_of_nonneg_left T (sub_nonneg.mpr o.le)]
  rw [st.chart.critical_value q s,norm_linear y,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos a.pos)
  have r₀ := (mul_le_mul_of_nonneg_left U (show 0 ≤ d*‖dyn c i‖ by positivity))
  linarith only [r₀,congrArg (d*·) D,pow_le_pow_left₀ y.le l 2]

end Stop

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
