module

public import MandelbrotArea.SurgeryFlightResponseLine
import Mathlib.Analysis.Complex.ExponentialBounds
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
# Comparing the simple-pole defects at all prefixes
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

@[expose] public def gauge (c : ℂ) (k i : ℕ) (A : ℝ) :=
  Real.log (‖critical i c‖/(‖critical k c‖/(40*A)))

@[expose] public def anchor (c : ℂ) (k : ℕ) (A : ℝ) :=
  critical k c/((40*A:ℝ):ℂ)

variable (Ω : Source c k r ρ A B δ)
include Ω

public lemma anchor_norm :
    ‖anchor c k A‖ = ‖critical k c‖/(40*A) := by
  have a := one_pos.trans_le Ω.norm
  rw [anchor,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

public lemma anchor_bound (l : i ≤ k) :
    40*(‖critical k c‖/(40*A)) ≤ ‖critical i c‖ := by
  have a := one_pos.trans_le Ω.norm
  rw [Ω.final,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [Ω.earlier i l]

public lemma gauge_pos (l : i ≤ k) : 1 ≤ gauge c k i A := by
  have a := one_pos.trans_le Ω.norm
  have p := norm_pos_iff.mpr (Ω.returns.no_center i)
  have q := norm_pos_iff.mpr (Ω.returns.no_center k)
  have v : 0 < ‖critical k c‖/(40*A) := by positivity
  rw [gauge,Real.le_log_iff_exp_le (by positivity),le_div_iff₀ v]
  linarith only [anchor_bound Ω l,
    mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le v.le,v]

public lemma cost_to_anchor (l : i ≤ k) :
    (∫ z in ball 0 4, ‖Ratio.drop (critical i c) z-Ratio.drop (anchor c k A) z‖) ≤
      66*π*gauge c k i A := by
  have a := one_pos.trans_le Ω.norm
  have q := norm_pos_iff.mpr (Ω.returns.no_center k)
  have v : anchor c k A ≠ 0 :=
    norm_pos_iff.mp (by rw [anchor_norm Ω];positivity)
  have E := Ratio.cost (Ω.returns.no_center i) v (by rw [anchor_norm Ω];exact anchor_bound Ω l)
  rwa [anchor_norm Ω] at E

public theorem difference_budget (l : i ≤ k) :
    Budget c (velocity c i - velocity c k)
      (fun z ↦ Ratio.field c i z - Ratio.field c k z)
      (66*π*(gauge c k i A+gauge c k k A)) := by
  obtain ⟨b,g⟩ := QuadTransfer.construct (Ω.returns.nonzero (k+1))
  let f := fun z ↦ Ratio.drop (critical i c) z - Ratio.drop (critical k c) z
  let V := fun (i : ℕ) z ↦ Ratio.drop (critical i c) z - Ratio.drop (anchor c k A) z
  have t : IntegrableOn f (ball 0 4) :=
    (Ratio.integrable _ _).sub (Ratio.integrable _ _)
  have j (i) : IntegrableOn (V i) (ball 0 4) :=
    (Ratio.integrable _ _).sub (Ratio.integrable _ _)
  refine ⟨(Ratio.field_integrable _ _).sub (Ratio.field_integrable _ _),
    f,t,?_,?_⟩
  · filter_upwards [Ratio.send g l,Ratio.send g le_rfl] with z x y
    unfold f
    linear_combination x-y
  have U : (∫ z in ball 0 4, ‖f z‖) ≤ ∫ z in ball 0 4, ‖V i z‖+‖V k z‖ := by
    apply setIntegral_mono_on t.norm ((j i).norm.add (j k).norm) measurableSet_ball
    intro z _
    rw [show f z = V i z - V k z by unfold f V;ring]
    exact norm_sub_le _ _
  rw [integral_add (j i).norm (j k).norm] at U
  rw [mul_add]
  exact U.trans (add_le_add (cost_to_anchor Ω l) (cost_to_anchor Ω le_rfl))

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
