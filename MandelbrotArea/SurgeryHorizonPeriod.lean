module

public import MandelbrotArea.SurgeryHorizonFirst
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
# An unconditional period bound for a center near an off-center multiplier mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}
open Crowd
variable {H : ↑components} {D : ℝ}

public structure First (c : ℂ) (R : ℝ) (H : ↑components) : Prop where
  near : dist c (central H).val ≤ 200000001*R
  earliest : ∀ V : ↑components, dist c (central V).val ≤ 200000001*R → period H ≤ period V

public lemma first (e : ∃ n : ℕ, ∃ H : ↑components, period H = n ∧
    dist c (central H).val ≤ 200000001*R) : ∃ H : ↑components, First c R H := by
  obtain ⟨H,q,t⟩ := Nat.find_spec e
  exact ⟨H,t,fun V v ↦ q.le.trans (Nat.find_min' e ⟨V,rfl,v⟩)⟩

public lemma log_period (H : ↑components) : 0 ≤ Real.log (period H) :=
  Real.log_nonneg (by exact_mod_cast period_pos H)

public theorem First.control (d : First c R H) (u : c ∉ attracting)
    (p : 0 < R) (w : ‖z‖ < 1) (h : dist (Dirichlet.g G z) c ≤ R) :
    period H*(1-‖z‖) ≤ 6002*(1+Real.log (period H))*period G := by
  rcases le_or_gt (dist c (central G).val) (2*R) with a|a
  · have l : (period H:ℝ) ≤ period G := by
      exact_mod_cast d.earliest G (by linarith only [a,p])
    apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self 1 (norm_nonneg z))).trans
    exact l.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by linarith only [log_period H]))
  have r := clear_before (n:=period H - 1) h (fun V v ↦ by
    have k := d.earliest _ v
    have y := period_pos H
    omega)
  have t := bound G w (center_half u G h a) (show (0:ℝ) < 200000000*R by positivity)
    r u (by rw [dist_comm]; linarith only [h])
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (period_pos H)] at t
  exact t

public theorem center (u : c ∉ attracting) (p : 0 < R) (w : ‖z‖ < 1)
    (h : dist (Dirichlet.g G z) c ≤ R) :
    ∃ H : ↑components, First c R H ∧
      period H * (1-‖z‖) ≤ 6002*(1+Real.log (period H))*period G := by
  obtain ⟨H,v⟩ := first (some_center u w p h)
  exact ⟨H,v,v.control u p w h⟩

public theorem First.charge (d : First c R H) (u : c ∉ attracting)
    (p : 0 < R) (w : ‖z‖ < 1) (h : dist (Dirichlet.g G z) c ≤ R)
    (q : period H ≤ n) :
    times n G * (1-‖z‖) ≤ 12004*((1+Real.log (period H))*times n H) := by
  have y := mul_le_mul_of_nonneg_right
    ((Approach.period_upper n G).trans (Approach.period_lower q).le) (sub_nonneg.mpr w.le)
  apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
  linarith only [y,mul_le_mul_of_nonneg_left (d.control u p w h) (times_nonneg n H)]

end Horizon

end
end MandelbrotArea.Periods.Surgery
