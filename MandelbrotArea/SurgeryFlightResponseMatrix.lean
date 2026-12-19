module

public import MandelbrotArea.SurgeryFlightResponseAtom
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
# A fixed-degree approximation for an entire prefix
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

@[expose] public def polesAt (c : ℂ) (k i : ℕ) (g₀ g₁ : ℕ → ℂ) (z : ℂ) :=
  ∑ j ∈ Finset.range i, kernel (g₀ j) (g₁ j) (critical k c*z/critical j c)

@[expose] public def coeff (c : ℂ) (k i : ℕ) (g₀ g₁ : ℕ → ℂ) (m : ℕ) :=
  ∑ j ∈ Finset.range i, (g₀ j+(m:ℂ)*g₁ j)*(critical k c/critical j c)^m

public lemma matrix (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (w : 1 ≤ R) (t : TestedOn c k R z)
    (p : ∀ j < i, ‖g₀ j‖ ≤ 4096*A/‖dyn c (j+1)‖)
    (q : ∀ j < i, ‖g₁ j‖ ≤ 4096*A/‖dyn c (j+1)‖) (N : ℕ) :
    ‖polesAt c k i g₀ g₁ z - poly (N:=N) (fun m ↦ coeff c k i g₀ g₁ m.val) z‖ ≤
      cost A R N * High.energy c k (N+1) := by
  have y : poly (N:=N) (fun m ↦ coeff c k i g₀ g₁ m.val) z =
      ∑ j ∈ Finset.range i, poly (N:=N) (fun m ↦
        (g₀ j+(m.val:ℂ)*g₁ j)*(critical k c/critical j c)^m.val) z := by
    simp only [poly,coeff,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [y,polesAt,← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (High.part c l (N+1))
    (cost_pos (one_pos.trans_le Ω.norm) (one_pos.trans_le w) N).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j m
  have d := Finset.mem_range.mp m
  exact atom Ω (d.le.trans l) w t (p j d) (q j d) N

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
