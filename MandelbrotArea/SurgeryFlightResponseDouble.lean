module

public import MandelbrotArea.SurgeryFlightResponseVelocity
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
# Taylor columns for variation of the derivative product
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

@[expose] public def residueColumn (c : ℂ) (k : ℕ) (b₁ : ℕ → ℂ) (j : ℕ) :=
  -2*critical k c^2*b₁ (j+1)

@[expose] public def squareColumn (c : ℂ) (k j : ℕ) :=
  critical k c^2/critical j c^2

public lemma residue_bound (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (g : Chain c i b₁) (q : j < i) :
    ‖residueColumn c k b₁ j‖ ≤ 4096*A/‖dyn c (j+1)‖ := by
  rw [residueColumn,norm_mul,norm_mul,norm_neg,Complex.norm_two,norm_pow,
    le_div_iff₀ (norm_pos_iff.mpr (Ω.returns.nonzero _))]
  linarith only [residue Ω l g (show j+1 ≤ i from q),Ω.norm]

public lemma square_bound (Ω : Source c k r ρ A B δ) (l : j ≤ k) :
    ‖squareColumn c k j‖ ≤ 4096*A/‖dyn c (j+1)‖ := by
  have t := norm_pos_iff.mpr (Ω.returns.no_center j)
  have e := factor Ω l
  rw [Ratio.factor,norm_div,←mul_div_assoc,div_le_iff₀ t] at e
  rw [squareColumn,norm_div,norm_pow,norm_pow,
    div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr (Ω.returns.nonzero _)),
    Rescaling.critical_step]
  linarith only [mul_le_mul_of_nonneg_right e t.le,
    mul_le_mul_of_nonneg_right Ω.norm (sq_nonneg (‖critical j c‖)),sq_nonneg (‖critical j c‖)]

public lemma double_eq (a b u z : ℂ) (q : a ≠ 0) :
    u^2 * pole a (2*a*b+1/a) (u*z) =
      kernel (-2*u^2*b) (u^2/a^2) (u*z/a) := by
  by_cases w : u*z = a
  · rw [pole,kernel,w,div_self q]
    simp
  have t := sub_ne_zero.mpr w
  rw [pole,kernel,show 1-u*z/a = -(u*z-a)/a by field_simp;ring]
  field_simp
  ring

public lemma background_eq (g : Chain c i b₁) (k : ℕ) (z : ℂ) :
    critical k c^2 * background c i b₁ (critical k c*z) =
      polesAt c k i (residueColumn c k b₁) (squareColumn c k) z := by
  rw [background,differential,Finset.mul_sum,polesAt]
  apply Finset.sum_congr rfl
  intro j m
  have w := Finset.mem_range.mp m
  rw [g.step j w]
  exact double_eq _ _ _ _ (regular_point g.regular w.le)

public lemma form_identity (s : InfiniteReturns c) (g : Chain c i b₁) (k : ℕ) (z : ℂ) :
    zoom (critical k c) (form c i b₁) z + critical k c*rate c i/z =
      polesAt c k i (residueColumn c k b₁) (squareColumn c k) z +
        (2/z^2+(critical k c/critical i c)/z) := by
  rw [zoom,form,← background_eq g,rate_eq g,g.last]
  have h := s.no_center k
  by_cases w : z = 0
  · simp [w]
  field_simp
  ring

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
