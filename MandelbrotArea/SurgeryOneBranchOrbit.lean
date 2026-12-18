module

public import MandelbrotArea.SurgeryOneBranchSeparation
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Only an orbit test remains after choosing a controlled branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


@[expose] public def OrbitTest (c : ℂ) (H : ↑components) (m : ℕ) (B : ℝ) :=
  ∀ i < m, dist (critical (period H) c) c ≤ B*‖critical i c‖^2

public theorem orbit (v : 0 < dist (critical p c) c) (l : 1 ≤ L) (b : 1 ≤ B)
    (a : ∀ i < m, dist (critical p c) c ≤ B*‖critical i c‖^2)
    (t : ∀ z, Earlier c m z → dist (critical p c) c ≤ L*dist (critical p c) z) :
    Cascade.Separated c p m (dist (critical p c) c/(1024*B*L^2)) := by
  let d := dist (critical p c) c
  have q := one_pos.trans_le l
  have k := one_pos.trans_le b
  let r := Real.sqrt (d/(1024*B))
  have e : 0 < r := by unfold r d; positivity
  have w : r^2 = d/(1024*B) := Real.sq_sqrt (by positivity)
  have earlier (i) (j : i < m) : 32*r ≤ ‖critical i c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,w]
    unfold d
    field_simp
    linarith only [a _ j]
  have u : critical p c ∈ Tube c {z | Earlier c m z} 1 (1/L) d := by
    refine ⟨by rw [one_mul],?_⟩
    intro z s
    rw [one_div,inv_mul_le_iff₀ q]
    exact t _ s
  rw [show dist (critical p c) c/(1024*B*L^2) = (1/L/1*r)^2 by
    rw [mul_pow,w];unfold d;field_simp]
  refine ⟨?_,?_⟩
  · intro i j
    have z := (div_le_one q).mpr l
    rw [div_one]
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_of_le_one_left e.le z).trans (by linarith only [earlier _ j,e])
  intro i j
  exact pow_le_pow_left₀ (by positivity)
    (earlier_lower (one_div_pos.mpr q) ((div_le_one q).mpr l) v u e earlier j) _

end OneBranch

end
end MandelbrotArea.Periods.Surgery
