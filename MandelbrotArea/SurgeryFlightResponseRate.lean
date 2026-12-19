module

public import MandelbrotArea.SurgeryFlightResponsePatch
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
# The double-pole profiles for all earlier derivative products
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

@[expose] public def slice (A R : ℝ) := 1/(128*R*A)

public lemma slice_pos (a : 1 ≤ A) (w : 1 ≤ R) :
    0 < slice A R ∧ 128*slice A R*R*A ≤ 1 := by
  have p := one_pos.trans_le a
  have y := one_pos.trans_le w
  unfold slice
  exact ⟨by positivity,by field_simp; norm_num⟩

@[expose] public def rateCost (c : ℂ) (k i : ℕ) (A R : ℝ) (N : ℕ) :=
  max 0 (FlightCut.cost c i (slice A R*‖critical k c‖)) +
    (cost A R N*High.energy c k (N+1)+(2*R^2+A*R))

public lemma rate_positive (a : 1 ≤ A) (w : 1 ≤ R) (c : ℂ) (k i N : ℕ) :
    0 < rateCost c k i A R N := by
  have p := one_pos.trans_le a
  have q := one_pos.trans_le w
  have e := High.positive c k (N+1)
  have y := cost_pos p q N
  unfold rateCost
  exact add_pos_of_nonneg_of_pos (le_max_left _ _) (by positivity)

public theorem response (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (w : 1 ≤ R) (N : ℕ) :
    Profile c k R (rate c i) (N:=N) (fun j ↦ -2*acceleration c k i j.val)
      (rateCost c k i A R N) := by
  obtain ⟨q,y⟩ := slice_pos Ω.norm w
  have p := one_pos.trans_le Ω.norm
  have t := one_pos.trans_le w
  have e := High.positive c k (N+1)
  have a := cost_pos p t N
  have g := canonical Ω.returns i
  have H := FlightCut.earlier Ω q (allowance Ω.norm w q y).1 l g
  have b : FlightCut.cost c i (slice A R*r) ≤ rateCost c k i A R N := by
    unfold rateCost
    rw [Ω.final]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨_,H.increase b,?_⟩
  intro z m
  rw [zoom,adjusted_eq Ω w q y m l]
  exact (form_fit Ω l w m N).trans (le_add_of_nonneg_left (le_max_left _ _))

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
