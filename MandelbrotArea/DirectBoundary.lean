module

public import MandelbrotArea.PureMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sharp convergence and singularity of all four zeta functions

They all converge throughout the closed half-plane Re s ≥ 1.
On approaching the endpoint from the right the first derivatives
all have unbounded negative real parts.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section


open MvPolynomial PolynomialGrid ArithmeticTerm OrdinaryZeta
open PositiveZeta (Z power reps)
open LSeries

public theorem boundary {f : ℕ → ℕ} {S : ℝ} (h : Below f S) (k : 1/64 ≤ S)
    (w : MapsRows f) : Boundary (build w) 1 := by
  have p := h.lattice k w
  have u := divergence (table w) (h.series k).summable (first_slow h k)
  have l := p.abscissa u
  refine ⟨p,l,fun s ↦ ⟨fun t ↦ ?_,p.summable⟩,p.blowup u,fun _ ↦ p.singular u⟩
  have e := ((p.summable_iff s).mp t).abscissaOfAbsConv_le
  rw [l] at e
  exact_mod_cast e

public theorem four_boundaries :
    Boundary radialPolynomial 1 ∧ Boundary interiorPolynomial 1 ∧
    Boundary escapePolynomial 1 ∧ Boundary exteriorPolynomial 1 :=
  ⟨boundary certified_double (by linarith [in_lower]) _,
    boundary certified_in (by linarith [in_lower]) _,
    boundary certified_out (by linarith [out_lower]) _,
    boundary certified_F F_lower _⟩

public theorem radial_derivative :
    Tendsto (fun x : ℝ ↦ (deriv (Z radialPolynomial) (x:ℂ)).re) (𝓝[>] 1) atBot := by
  simpa [comp_def] using tendsto_neg_atTop_atBot.comp four_boundaries.1.2.2.2.1

end
end MandelbrotArea.PureZeta
