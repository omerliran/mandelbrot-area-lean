module

public import MandelbrotArea.SurgeryFlightResponseCommon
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
# Affine Taylor coefficients of a normalized pole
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

/-- Both simple and double poles give Taylor coefficients affine in
their index. Keeping both terms enables one remainder estimate. -/
@[expose] public def kernel (a b t : ℂ) : ℂ :=
  a/(1-t)+b*t/(1-t)^2

public lemma difference (a b t : ℂ) (w : 1-t ≠ 0) :
    kernel a b t = a+t*kernel (a+b) b t := by
  unfold kernel
  field_simp
  ring

public lemma expansion (a b t : ℂ) (w : 1-t ≠ 0) (N : ℕ) :
    kernel a b t - (∑ j ∈ Finset.range N, (a+(j:ℂ)*b)*t^j) =
      t^N*kernel (a+(N:ℂ)*b) b t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,difference _ _ _ w,Nat.cast_succ,pow_succ]
    rw [show a+(N+1:ℂ)*b = a+(N:ℂ)*b+b by ring]
    ring

public lemma polynomial (a b u x z : ℂ) (w : 1-u*z/x ≠ 0) (N : ℕ) :
    kernel a b (u*z/x) - poly (N:=N) (fun j ↦ (a+(j.val:ℂ)*b)*(u/x)^j.val) z =
      (u*z/x)^(N+1)*kernel (a+(N+1:ℂ)*b) b (u*z/x) := by
  have t := expansion a b _ w (N+1)
  rw [Nat.cast_succ,← Fin.sum_univ_eq_sum_range] at t
  convert t using 2
  unfold poly
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← mul_pow,div_mul_eq_mul_div]

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
