module

public import MandelbrotArea.SurgeryHorizonCoverage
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
# Hyperbolic derivative and pseudohyperbolic radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

@[expose] public def room (z : ℂ) := 1 - ‖z‖^2
@[expose] public def gain (f : ℂ → ℂ) (z : ℂ) := room z * ‖deriv f z‖ / room (f z)
@[expose] public def gap (w z : ℂ) := room (mobius w z)

public lemma positive (h : ‖z‖ < 1) : 0 < room z :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h (by decide : (2:ℕ) ≠ 0))

public lemma valid (u : ‖w‖ < 1) (v : ‖z‖ < 1) : 0 < gap w z :=
  positive (norm_mobius_lt_one u v)

public lemma at_zero (f : ℂ → ℂ) (v : f 0 = 0) : gain f 0 = ‖deriv f 0‖ := by
  simp [gain,room,v]

public lemma chain (a : AnalyticAt ℂ f (g z)) (b : AnalyticAt ℂ g z) (v : ‖g z‖ < 1) :
    gain (f ∘ g) z = gain f (g z) * gain g z := by
  have t := positive v
  rw [gain,gain,gain,deriv_comp _ a.differentiableAt b.differentiableAt,comp_apply,norm_mul]
  field_simp

public lemma defect (u : ‖w‖ < 1) (v : ‖z‖ < 1) :
    gap w z * ‖1-conj w*z‖^2 = room w * room z := by
  have p := norm_mobius_denom_pos u v
  have e := NeutralCycle.Pick.defect w z
  rw [norm_sub_rev _ (1:ℂ),norm_sub_rev z w] at e
  rw [gap,room,mobius_def,norm_div,div_pow,sub_mul,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ p.ne'),e,room,room]
  ring

public lemma mobius_gain (u : ‖w‖ < 1) (v : ‖z‖ < 1) :
    gain (mobius w) z = 1 := by
  have p := norm_mobius_denom_pos u v
  have j := positive (norm_mobius_lt_one u v)
  rw [gain,div_eq_one_iff_eq j.ne',deriv_mobius u v,norm_div,norm_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonpos (sub_nonpos.mpr (pow_le_one₀ (norm_nonneg _) u.le)),
    neg_sub,Complex.ofReal_one,← mul_div_assoc,div_eq_iff (pow_ne_zero _ p.ne')]
  exact (mul_comm _ _).trans (defect u v).symm

public lemma mobius_analytic (u : ‖w‖ < 1) : AnalyticOnNhd ℂ (mobius w) Renorm.disk :=
  fun _ y ↦ (contDiffAt_mobius (n:=⊤) u (mem_ball_zero_iff.mp y)).analyticAt

end Flow

end
end MandelbrotArea.Periods.Surgery
