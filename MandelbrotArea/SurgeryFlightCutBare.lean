module

public import MandelbrotArea.SurgeryFlightCutCap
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
# A common region for testing every prefix form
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

/-- One point where every prefix agrees with its unadjusted form. -/
@[expose] public def Bare (c : ℂ) (k : ℕ) (t : ℝ) (z : ℂ) : Prop :=
  t < ‖z‖ ∧ ∀ i ≤ k, z ∉ patch c i t

public lemma Bare.eq (y : Bare c k t z) (w : Window c k t) (l : i ≤ k) (b : ℕ → ℂ) :
    adjusted c i t b z = form c i b z :=
  w.outside_to y.1 (fun j v ↦ y.2 j (v.le.trans l))

public lemma source_bare (Ω : Source c k r R A B δ) (p : 0 < μ) (u : 128*μ*A ≤ 1)
    (m : μ*r < ‖z‖) (w : ‖z‖ ≤ 1/(128*A)*r) :
    Bare c k (μ*r) z := by
  have a := one_pos.trans_le Ω.norm
  refine ⟨m,?_⟩
  intro i l v
  have g := (window Ω p u).near l v
  have d : A*(1/(128*A)*r) = r/128 := by field_simp
  linarith only [Ω.earlier i l,mul_le_mul_of_nonneg_left g a.le,
    mul_le_mul_of_nonneg_left w a.le,d,Ω.pos]

public lemma target_bare (Ω : Source c k r R A B δ) (p : 0 < μ) (u : 128*μ*A ≤ 1)
    (m : x ∈ ball c (R/128))
    (f : ∀ i ≤ k, 128*μ*A*r < dist (critical i c) ((quad c)^[k] x)) :
    Bare c k (μ*r) ((quad c)^[k] x) := by
  have v : μ ≤ 1/128 := by
    linarith only [mul_le_mul_of_nonneg_left Ω.norm p.le,u]
  constructor
  · have y := (Ω.comparable le_rfl m).1
    rw [Ω.final] at y
    linarith only [mul_le_mul_of_nonneg_right v Ω.pos.le,Ω.pos,y]
  intro i l g
  have W := window Ω p u
  have z : R*‖dyn c i‖ ≤ 16*r := by
    linarith only [Ω.clear.slope l,W.near l g,Ω.terminal m]
  have a := one_pos.trans_le Ω.norm
  have d : 2*(μ*r)^2*‖dyn c i‖ ≤ 128*μ*A*r := by
    rw [mul_pow,← Ω.scale]
    linarith only [mul_le_mul_of_nonneg_left z (mul_nonneg (sq_nonneg μ) a.le),
      mul_le_mul_of_nonneg_right v (show 0 ≤ μ*A*r by have := Ω.pos; positivity),
      show 0 ≤ μ*A*r by have := Ω.pos; positivity]
  exact (f i l).not_ge ((dist_comm _ _).trans_le ((mem_closedBall.mp (W.outer l g)).trans d))

end FlightCut

end
end MandelbrotArea.Periods.Surgery
