module

public import MandelbrotArea.SurgeryDoubleArm
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Uniform off-center control by the least period in a nearby disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


variable {H : ↑components}

public theorem period_bound (d : Horizon.First c R H) (u : c ∉ attracting)
    (p : 0 < R) (w : ‖z‖ < 1) (b : 0 ≤ s) (v : s ≤ 1/1000)
    (q : dist (Dirichlet.g G z) c ≤ 2*s*R) :
    period H*(1-‖z‖) ≤ (187+270000*s)*period G := by
  have a : dist (Dirichlet.g G z) c ≤ R := q.trans
    (by linarith only [p,mul_le_mul_of_nonneg_right v p.le])
  rcases le_total ‖z‖ (1/2) with l|l
  · have y := Crowd.center_square u G w a
    have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-‖z‖ by linarith only [l]) 2) (dist_nonneg (x:=c) (y:=(central G).val))
    have h : (period H:ℝ) ≤ period G := by
      exact_mod_cast d.earliest G (by linarith only [y,j,p])
    apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self 1 (norm_nonneg z))).trans
    exact h.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [b]))
  have r := Horizon.clear_before (n:=period H - 1) a (fun V t ↦ by
    have k := d.earliest _ t
    have y := period_pos H
    omega)
  have t := weight G w l (show (0:ℝ) < 200000000*R by positivity) b v r u
    (by rw [dist_comm,safe]; linarith only [q])
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (period_pos H)] at t
  exact t

public theorem center (u : c ∉ attracting) (p : 0 < R) (w : ‖z‖ < 1)
    (b : 0 ≤ s) (v : s ≤ 1/1000) (q : dist (Dirichlet.g G z) c ≤ 2*s*R) :
    ∃ H : ↑components, Horizon.First c R H ∧
      period H*(1-‖z‖) ≤ (187+270000*s)*period G := by
  obtain ⟨H,d⟩ := Horizon.first (Horizon.some_center u w p (q.trans
    (by linarith only [p,mul_le_mul_of_nonneg_right v p.le])))
  exact ⟨H,d,period_bound d u p w b v q⟩



public theorem absolute (u : c ∉ attracting) (p : 0 < r) (w : ‖z‖ < 1)
    (q : dist (Dirichlet.g G z) c ≤ r) :
    ∃ H : ↑components, Horizon.First c (500*r) H ∧
      period H*(1-‖z‖) ≤ 457*period G := by
  obtain ⟨H,d,k⟩ := center (G:=G) (z:=z) u (show 0 < 500*r by positivity) w
    (by norm_num) (le_refl (1/1000 : ℝ)) (by linarith only [q])
  exact ⟨H,d,by linarith only [k]⟩

public theorem location (u : c ∉ attracting) (w : ‖z‖ < 1) :
    ∃ H : ↑components, dist c (central H).val ≤
      100000000500*dist (Dirichlet.g G z) c ∧
      period H*(1-‖z‖) ≤ 457*period G := by
  have p : 0 < dist (Dirichlet.g G z) c := dist_pos.mpr
    (fun h ↦ Approach.omission u G ⟨z,mem_ball_zero_iff.mpr w,h⟩)
  obtain ⟨H,d,k⟩ := absolute (G:=G) (z:=z) u p w le_rfl
  exact ⟨H,by linarith only [d.near],k⟩

end Double

end
end MandelbrotArea.Periods.Surgery
