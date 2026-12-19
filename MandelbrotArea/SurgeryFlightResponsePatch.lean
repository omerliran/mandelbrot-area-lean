module

public import MandelbrotArea.SurgeryFlightResponseAcceleration
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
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
# A single cutoff for all the polynomial tests on a shielded prefix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightResponse

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet Prefix Punctures
open Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open FlightPressure
open Pushforward (invDyn poles)
open scoped Classical

variable {D V₀ : Set ℂ} {F G H : ℂ → ℂ} {u p : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ} {b₁ : ℕ → ℂ}
variable {K d η μ ν ρ θ X T : ℝ}
variable {a₀ a₁ : ℂ}
open FlightWindow
variable {g₀ g₁ : ℕ → ℂ}
open QuadTransfer.Cutoff

public lemma allowance (a : 1 ≤ A) (w : 1 ≤ R) (q : 0 < μ)
    (y : 128*μ*R*A ≤ 1) :
    128*μ*A ≤ 1 ∧ μ < 1/R ∧ 16*μ^2*A*R < 1/R := by
  have p := one_pos.trans_le a
  have t := one_pos.trans_le w
  have j : 128*μ*A ≤ 1 := by
    linarith only [y,mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 128*μ*A)]
  have v : 128*μ*R ≤ 1 := by
    linarith only [y,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 128*μ*R)]
  refine ⟨j,(lt_div_iff₀ t).mpr (by linarith only [v]),?_⟩
  rw [lt_div_iff₀ t]
  linarith only [mul_le_mul_of_nonneg_right y (mul_pos q t).le,v]

public lemma outside (Ω : Source c k r ρ A B δ) (w : 1 ≤ R)
    (q : 0 < μ) (y : 128*μ*R*A ≤ 1) (t : TestedOn c k R z) (l : j ≤ k) :
    critical k c*z ∉ patch c j (μ*r) := by
  obtain ⟨U,_,V⟩ := allowance Ω.norm w q y
  have W := FlightCut.window Ω q U
  intro h
  have f := W.near l h
  rw [norm_mul,Ω.final] at f
  have p := Ω.pos
  have a := one_pos.trans_le Ω.norm
  have g : (1/R)*r ≤ dist (critical k c*z) (critical j c) := by
    rw [dist_comm,dist_eq_norm]
    have i := t.2.2 j l
    rw [dist_eq_norm,div_sub' (Ω.returns.no_center k),norm_div,Ω.final,
      le_div_iff₀ p] at i
    exact i
  have e := g.trans (mem_closedBall.mp (W.outer l h))
  have o : r^2*‖dyn c j‖ ≤ 4*A*‖critical j c‖ := by
    rw [← Ω.scale]
    linarith only [mul_le_mul_of_nonneg_left (Ω.clear.slope l) a.le]
  have b := f.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.2.1 p.le)
    (by norm_num))
  linarith only [e,mul_lt_mul_of_pos_right V p,
    mul_le_mul_of_nonneg_left o (sq_nonneg μ),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ μ^2*A)]

public lemma adjusted_eq (Ω : Source c k r ρ A B δ) (w : 1 ≤ R)
    (q : 0 < μ) (y : 128*μ*R*A ≤ 1) (t : TestedOn c k R z) (l : i ≤ k) (b : ℕ → ℂ) :
    adjusted c i (μ*r) b (critical k c*z) = form c i b (critical k c*z) := by
  obtain ⟨U,V,_⟩ := allowance Ω.norm w q y
  apply (FlightCut.window Ω q U).outside_to
  · rw [norm_mul,Ω.final,mul_comm μ]
    exact mul_lt_mul_of_pos_left (V.trans_le t.1) Ω.pos
  intro j m
  exact outside Ω w q y t (m.le.trans l)

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
