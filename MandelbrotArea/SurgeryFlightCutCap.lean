module

public import MandelbrotArea.SurgeryFlightCutAllowance
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A uniform transfer cost at a strong shielded return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b b' : ℕ → ℂ} {d θ η ρ : ℝ}
open Ramified.Landing.FullPull.Gap
open QuadTransfer.Bands.Test (Budget)
variable {μ ν ι γ : ℝ}

public lemma window (Ω : Source c k r R A B δ) (p : 0 < μ) (u : 128*μ*A ≤ 1) :
    Window c k (μ*r) := by
  have v : μ ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left Ω.norm p.le,u,p]
  have g : 128*(μ*r)^2 ≤ R := by
    apply le_of_mul_le_mul_left _ (show 0 < A by linarith only [Ω.norm])
    rw [Ω.scale]
    have m : 128*μ^2*A ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right u p.le,v]
    linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg r)]
  have y := Ω.pos
  exact ⟨mul_pos p y,by positivity,Ω.clear.inj.mono (ball_subset_ball g),
    fun i l x m ↦ Ω.clear.avoids i l x (ball_subset_ball g m)⟩

@[expose] public def cap (μ δ : ℝ) :=
  48*π + 4*π*Real.log (4/μ) + 2*π*Real.log (40/(μ^2*δ))

public lemma Window.bounded (h : Window c k (μ*r)) (p : 0 < μ) (v : μ ≤ 1)
    (d : 0 < δ) (m : ‖critical k c‖ = r) (e : δ ≤ ‖dyn c (k+1)‖) (g : Chain c k b) :
    Budget c (mass b k) (adjusted c k (μ*r) b) (cap μ δ) := by
  have y := pos_of_mul_pos_right h.pos p.le
  apply (h.budget le_rfl (by rw [m]; exact mul_le_of_le_one_left y.le v) g).increase
  have z := norm_pos_iff.mpr (h.regular le_rfl)
  rw [Rescaling.critical_step,m] at e
  unfold cap
  rw [m,show 4*r/(μ*r) = 4/μ by field_simp]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (by positivity)
  field_simp
  linarith only [e]

public theorem budget (Ω : Source c k r R A B δ) (p : 0 < μ) (u : 128*μ*A ≤ 1)
    (d : 0 < δ) (g : Chain c k b) :
    Budget c (mass b k) (adjusted c k (μ*r) b) (cap μ δ) :=
  (window Ω p u).bounded p
    (by linarith only [mul_le_mul_of_nonneg_left Ω.norm p.le,u,p]) d Ω.final Ω.slope g

end FlightCut

end
end MandelbrotArea.Periods.Surgery
