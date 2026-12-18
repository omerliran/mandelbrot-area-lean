module

public import MandelbrotArea.RamifiedFactor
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
# Removing a simple zero and propagating the upper bound from the base parameter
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

public lemma divide (e : f 0 = 0) (t : u ≠ 0) :
    dslope f 0 u = f u/u := by
  rw [dslope_of_ne f t,slope_def_field,e,sub_zero,sub_zero]

public lemma disk_in (m : u ∈ closedBall (0:ℂ) 3) : u ∈ ball (0:ℂ) 8 :=
  closedBall_subset_ball (by norm_num : (3:ℝ) < 8) m

public lemma barrier (h : AnalyticOnNhd ℂ f (ball 0 8)) (e : f 0 = 0)
    (away : ∀ u ∈ zone, f u ≠ 0) (d : deriv f 0 ≠ 0)
    (k : ∀ z : ℂ, ‖z‖ = 3 → 1 ≤ K*‖f z‖)
    (m : u ∈ closedBall (0:ℂ) 3) : 1 ≤ 3*K*‖dslope f 0 u‖ := by
  have s : AnalyticOnNhd ℂ (dslope f 0) (closedBall 0 3) :=
    fun z v ↦ (h z (disk_in v)).dslope
  refine minimum (by norm_num) s ?_ ?_ m
  · intro z v
    rcases eq_or_ne z 0 with rfl|l
    · rwa [dslope_same]
    rw [divide e l]
    exact div_ne_zero (away z ⟨l,mem_ball_zero_iff.mp (disk_in v)⟩) l
  intro z t
  rw [mem_sphere,dist_zero_right] at t
  have j : z ≠ 0 := norm_ne_zero_iff.mp (by rw [t]; norm_num)
  rw [divide e j,norm_div,t]
  linarith only [k z t]

@[expose] public def price (K A : ℝ) :=
  Real.exp (2 * Real.log (3*K*A + 1) * 1) * A

public lemma price_pos (K : ℝ) (a : 0 < A) : 0 < price K A := by
  unfold price
  positivity

public theorem via_zero (h : AnalyticOnNhd ℂ f (ball 0 8)) (e : f 0 = 0)
    (away : ∀ u ∈ zone, f u ≠ 0) (d : deriv f 0 ≠ 0)
    (k : ∀ z : ℂ, ‖z‖ = 3 → 1 ≤ K*‖f z‖) (p : 0 < K)
    (a : 0 < A) (v : ‖f 1‖ ≤ A) :
    ‖deriv f 0‖ ≤ price K A := by
  have s : ball (1:ℂ) 2 ⊆ closedBall (0:ℂ) 3 :=
    (ball_subset_ball' (by norm_num : (2:ℝ)+dist (1:ℂ) 0 ≤ 3)).trans ball_subset_closedBall
  have u : AnalyticOnNhd ℂ (dslope f 0) (ball 1 2) :=
    fun z m ↦ (h z (disk_in (s m))).dslope
  have g : 1 < 3*K*A+1 := lt_add_of_pos_left _ (by positivity)
  have q : ‖dslope f 0 1‖ ≤ A := by rw [divide e one_ne_zero,div_one]; exact v
  have w := harnack (by norm_num : (0:ℝ) < 2) (by positivity : 0 < 3*K) g u
    (fun _ m ↦ barrier h e away d k (s m))
    (by linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 3*K by positivity)])
    (z := 0) (T := 1) (by norm_num) (by norm_num)
  rw [dslope_same] at w
  exact w.trans (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le)

end
end MandelbrotArea.Periods.Ramified
