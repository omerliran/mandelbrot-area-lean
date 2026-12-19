module

public import MandelbrotArea.SurgeryFlightResponseDrops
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
# Exact response coefficients and their approximation error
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

/-- Response of the logarithmic critical value at time i to the
perturbation $u^2(u/z)^m$ along the orbit, holding c fixed. -/
@[expose] public def pulse (c : ℂ) (k i m : ℕ) :=
  critical k c^2*Ratio.factor c i *
    ∑ j ∈ Finset.range i, (critical k c/critical j c)^m / dyn c (j+1)

public lemma line_coeff (c : ℂ) (i k m : ℕ) :
    coeff c k i (line c k i) 0 m = -2*pulse c k i m := by
  simp only [coeff,line,Pi.zero_apply,mul_zero,add_zero,pulse,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

public lemma line_fit (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (w : 1 ≤ R) (t : TestedOn c k R z) (N : ℕ) :
    ‖zoom (critical k c) (Ratio.field c i) z + critical k c*velocity c i/z -
      poly (N:=N) (fun m ↦ -2*pulse c k i m.val) z‖ ≤
      cost A R N * High.energy c k (N+1)+A*R := by
  have p := one_pos.trans_le Ω.norm
  have q := one_pos.trans_le w
  have X := matrix Ω l w t (g₀:=line c k i) (g₁:=0) (fun j _ ↦ line_bound Ω l j)
    (fun _ _ ↦ by rw [Pi.zero_apply,norm_zero]; positivity) N
  simp only [line_coeff] at X
  rw [identity Ω.returns,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add X ?_
  rw [norm_div,div_eq_mul_one_div]
  have y := (show 0 < 1/R by positivity).trans_le t.1
  have T : 1/‖z‖ ≤ R := by
    rw [div_le_iff₀ y,mul_comm]
    exact (div_le_iff₀ q).mp t.1
  exact mul_le_mul (ratio Ω l) T (by positivity) p.le

@[expose] public def lineCost (c : ℂ) (k i : ℕ) (A R : ℝ) (N : ℕ) :=
  66*π*(gauge c k i A+gauge c k k A) + 2*(cost A R N*High.energy c k (N+1)+A*R)

public lemma line_positive (Ω : Source c k r ρ A B δ) (l : i ≤ k) (w : 1 ≤ R) (N : ℕ) :
    0 < lineCost c k i A R N := by
  have t := one_pos.trans_le (gauge_pos Ω l)
  have u := one_pos.trans_le (gauge_pos Ω le_rfl)
  have p := one_pos.trans_le Ω.norm
  have q := one_pos.trans_le w
  have e := High.positive c k (N+1)
  have y := cost_pos p q N
  unfold lineCost
  positivity

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
