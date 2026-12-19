module

public import MandelbrotArea.SurgeryFlightResponseDouble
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
# The logarithmic derivative response and error of its Taylor truncation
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

@[expose] public def adjoint (c : ℂ) (i j : ℕ) :=
  (Ratio.factor c i + bend c i-bend c j)/dyn c j

public lemma canonical (s : InfiniteReturns c) (i : ℕ) :
    Chain c i (adjoint c i) := by
  obtain ⟨b,g⟩ := QuadTransfer.construct (s.nonzero (i+1))
  have f (j) (l : j ≤ i) : adjoint c i j = b j := by
    rw [adjoint,Ratio.factor,← g.first,← g.partial_sum l,
      add_sub_cancel_right,mul_div_cancel_left₀ _ (s.nonzero _)]
  refine ⟨g.regular,(f _ le_rfl).trans g.last,?_⟩
  intro j l
  rw [f j l.le,f (j+1) l,g.step j l]

/-- Variation of the logarithmic derivative product at time i under
the perturbation $u^2(u/z)^m$ along the orbit, holding c fixed. -/
@[expose] public def acceleration (c : ℂ) (k i m : ℕ) :=
  ∑ j ∈ Finset.range i, (adjoint c i (j+1) - (m:ℂ)/(2*critical j c^2))*
    (critical k c^2*(critical k c/critical j c)^m)

public lemma column_coeff (c : ℂ) (i k m : ℕ) :
    coeff c k i (residueColumn c k (adjoint c i)) (squareColumn c k) m =
      -2*acceleration c k i m := by
  rw [coeff,acceleration,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [residueColumn,squareColumn,div_eq_mul_inv _ (2*_)]
  rw [mul_inv]
  ring

public lemma form_fit (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (w : 1 ≤ R) (t : TestedOn c k R z) (N : ℕ) :
    ‖zoom (critical k c) (form c i (adjoint c i)) z + critical k c*rate c i/z -
      poly (N:=N) (fun m ↦ -2*acceleration c k i m.val) z‖ ≤
      cost A R N * High.energy c k (N+1)+(2*R^2+A*R) := by
  have p := one_pos.trans_le Ω.norm
  have q := one_pos.trans_le w
  have g := canonical Ω.returns i
  have X := matrix Ω l w t (g₀:=residueColumn c k (adjoint c i)) (g₁:=squareColumn c k)
    (fun _ d ↦ residue_bound Ω l g d) (fun _ d ↦ square_bound Ω (d.le.trans l)) N
  simp only [column_coeff] at X
  rw [form_identity Ω.returns g,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add X ((norm_add_le _ _).trans ?_)
  have y := (show 0 < 1/R by positivity).trans_le t.1
  have T : 1/‖z‖ ≤ R := by
    rw [div_le_iff₀ y,mul_comm]
    exact (div_le_iff₀ q).mp t.1
  rw [norm_div,Complex.norm_two,norm_pow,norm_div,div_eq_mul_one_div,
    show 1/‖z‖^2 = (1/‖z‖)^2 by rw [div_pow,one_pow],div_eq_mul_one_div ‖_ / _‖]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) T 2)
    (by norm_num)) (mul_le_mul (ratio Ω l) T (by positivity) p.le)

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
