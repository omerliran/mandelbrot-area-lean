module

public import MandelbrotArea.SurgeryFlightResponseBend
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
# Taylor columns for the simple-pole variation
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

@[expose] public def line (c : ℂ) (k i j : ℕ) :=
  -2*(critical k c)^2*Ratio.factor c i / dyn c (j+1)

public lemma line_bound (Ω : Source c k r ρ A B δ) (l : i ≤ k) (j : ℕ) :
    ‖line c k i j‖ ≤ 4096*A/‖dyn c (j+1)‖ := by
  rw [line,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_two,norm_pow]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  linarith only [factor Ω l,Ω.norm]

public lemma line_eq (s : InfiniteReturns c) (i j k : ℕ) (z : ℂ) :
    critical k c^2*(Ratio.factor c i*(invDyn c j/(critical k c*z-critical j c))) =
      kernel (line c k i j) 0 (critical k c*z/critical j c) := by
  have p := s.no_center j
  have q := s.nonzero j
  rw [line,kernel,dyn_succ,invDyn,zero_mul,zero_div,add_zero,
    show 1 - critical k c*z/critical j c =
      -(critical k c*z-critical j c)/critical j c by field_simp; ring]
  simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_neg]
  field_simp

public lemma parts (s : InfiniteReturns c) (i k : ℕ) (z : ℂ) :
    Ratio.part c k i z = polesAt c k i (line c k i) 0 z := by
  simp only [Ratio.part,poles,Ratio.points,Finset.mul_sum,polesAt,Pi.zero_apply,line_eq s]

public lemma identity (s : InfiniteReturns c) (i k : ℕ) (z : ℂ) :
    zoom (critical k c) (Ratio.field c i) z + critical k c*velocity c i/z =
      polesAt c k i (line c k i) 0 z + (critical k c/critical i c)/z := by
  rw [← parts s,zoom,Ratio.field,Ratio.part]
  have h := s.no_center k
  simp only [div_eq_mul_inv,mul_inv]
  field_simp
  ring

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
