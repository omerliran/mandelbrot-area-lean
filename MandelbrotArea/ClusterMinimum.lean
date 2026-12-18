module

public import MandelbrotArea.ClusterRim
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The simultaneous quotient has an explicit positive lower bound

The punctured neighborhood argument recovers the estimate even at
centers where a direct cancellation is impossible.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


@[expose] public def cost (L : ℝ) (n : ℕ) (I : Finset (↑components)) :=
  (16*L)^mass n I * ((n:ℝ)+1)^3

public lemma block_near (s : c ∉ attracting) (I : Finset (↑components)) (i : ℕ) (x : ℂ) :
    ∀ᶠ y in 𝓝[≠] x, block c i I y ≠ 0 := by
  have h : ∀ᶠ y in 𝓝[≠] x, ∀ G ∈ I, y ≠ (central G).val := by
    apply (eventually_all_finset I).mpr
    intro G _
    by_cases e : x = (central G).val
    · subst x
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds
  filter_upwards [h] with y hy
  exact Finset.prod_ne_zero_iff.mpr fun G b ↦ piece_ne s (hy G b) i

public theorem minimum (l : Contains c H n (L*r) I) (o : Outer c r I) (u : H ∈ I)
    (s : c ∉ attracting) (p : period H ≤ n) (a : 1 ≤ L) (j : i ≤ n)
    (v : ∀ z, AnalyticAt ℂ g z) (e : ∀ z, dyn z i = block c i I z * g z)
    (h : x ∈ ball c (L*r)) :
    1 ≤ cost L n I * ‖g x‖ := by
  have b := zero_le_one.trans a
  have y := tendsto_nhdsWithin_of_tendsto_nhds (s:={x}ᶜ)
    ((v x).continuousAt.norm.tendsto.const_mul (cost L n I))
  apply ge_of_tendsto y
  filter_upwards [block_near s I i x,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h)]
    with z q k
  have d := raw l o u s p a k j
  rw [e,norm_mul] at d
  have t : ((i:ℝ)+1)^3 ≤ ((n:ℝ)+1)^3 := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_right j 1) _
  have f := d.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right t (by positivity)) (by positivity))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr q)
  unfold cost
  linarith only [f]

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
