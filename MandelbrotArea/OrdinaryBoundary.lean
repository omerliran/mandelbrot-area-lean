module

public import MandelbrotArea.OrdinaryMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The precise boundary of absolute convergence

The ordinary polynomial zeta values used for the two areas are
finite at one. At that point even a local analytic continuation
from the right is impossible.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open MvPolynomial PolynomialGrid ArithmeticTerm
open PositiveZeta (OnLattice Z)

open LSeries
open PositiveZeta (reps power)
open Circuit (inside outside)

@[expose] public def Boundary {ι : Type} (q : MvPolynomial ι ℤ) (k : ℕ) :=
  OnLattice q ∧
  abscissaOfAbsConv (reps q) = 1 ∧
  (∀ s : ℂ, Summable (fun x ↦ power q x s) ↔ 1 ≤ s.re) ∧
  Tendsto (fun x : ℝ ↦ ((-1:ℂ)^k * iteratedDeriv k (Z q) (x:ℂ)).re)
    (𝓝[>] 1) atTop ∧
  ∀ G : ℂ → ℂ, G =ᶠ[𝓝[{s : ℂ | 1 < s.re}] 1] Z q → ¬AnalyticAt ℂ G 1

public theorem boundary {d : ℕ → ℕ} (D : Data d) {k : ℕ}
    (h : Summable (jump d)) (a : ¬Summable (momentCost d k)) :
    Boundary (P D) k := by
  have p := convergent D h
  have u := divergence D h a
  have l := p.abscissa u
  refine ⟨p,l,fun s ↦ ⟨fun t ↦ ?_,p.summable⟩,p.blowup u,fun _ ↦ p.singular u⟩
  have e := ((p.summable_iff s).mp t).abscissaOfAbsConv_le
  rw [l] at e
  exact_mod_cast e

public theorem both_boundaries :
    Boundary (P inside) 1 ∧ Boundary (P outside) 5 :=
  ⟨boundary inside inside_sum.summable inside_slow,
    boundary outside outside_sum.summable outside_slow⟩

public theorem derivative :
    Tendsto (fun x : ℝ ↦ (deriv (Z (P inside)) (x:ℂ)).re) (𝓝[>] 1) atBot := by
  simpa [comp_def] using tendsto_neg_atTop_atBot.comp both_boundaries.1.2.2.2.1

end
end MandelbrotArea.OrdinaryZeta
