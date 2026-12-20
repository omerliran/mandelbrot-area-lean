module

public import MandelbrotArea.RadialSumQuadraticExactStart
public import MandelbrotArea.RadialSumQuadraticExpression
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Validation in the closed-form grammar for the finite contribution
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

public lemma express_mass (e : 3 ≤ p) : Expressible (mass p) :=
  ((express_zeta (by omega : 1 < p-1)).sub (express_zeta (by omega : 1 < p))).div
    (express_zeta (by omega)) (zeta_pos (by omega)).ne'

public lemma express_cosine (e : 3 ≤ p) : Expressible (cosine p) :=
  (Expressible.one.div (express_zeta (by omega : 1 < p)) (zeta_pos (by omega)).ne').sub
    Expressible.one

public theorem express_alpha : Expressible alpha :=
  Expressible.one.div (Expressible.one.sub (express_mass (by decide : 3 ≤ 4)))
    (sub_pos.mpr (mass_lt (by decide))).ne'

public theorem express_beta : Expressible beta :=
  (express_alpha.mul ((express_cosine (by decide : 3 ≤ 4)).add
    (express_cosine (by decide : 3 ≤ 6)))).div
    (Expressible.one.add (express_cosine (by decide : 3 ≤ 6))) (angle_pos (by decide)).ne'

public theorem express_gamma : Expressible gamma := by
  have m := express_mass (by decide : 3 ≤ 4)
  have n := express_mass (by decide : 3 ≤ 6)
  have k := express_mass (by decide : 3 ≤ 8)
  exact (((Expressible.one.div Expressible.two (by norm_num)).add
    (express_alpha.mul ((m.add (Expressible.two.mul n)).add k))).sub
      ((Expressible.two.mul express_beta).mul (n.add k))).div (Expressible.one.sub k)
        (sub_pos.mpr (mass_lt (by decide))).ne'

public theorem express_start : Expressible exactStart := by
  have u : Expressible 239 := by simpa using Expressible.nat 239
  have v : Expressible 494 := by simpa using Expressible.nat 494
  have w : Expressible 255 := by simpa using Expressible.nat 255
  have d : Expressible 1024 := by simpa using Expressible.nat 1024
  exact (Expressible.pi.mul (((u.mul express_alpha).sub
    (v.mul express_beta)).add (w.mul express_gamma))).div d (by norm_num)

public theorem sum_from_remainder (x : ℝ) (h : Expressible x)
    (t : HasSum remaining x) :
    ∃ e : Candidate.Swarm.ClosedForm, e.valid ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = e.value := by
  have n : Expressible (-2) := by simpa using (Expressible.nat 0).sub Expressible.two
  obtain ⟨e,p,a⟩ := n.mul (express_start.add h)
  exact ⟨e,p,by rw [exact_sum,t.tsum_eq,a,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]⟩

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
