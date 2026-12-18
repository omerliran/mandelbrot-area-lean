module

public import MandelbrotArea.SurgeryBlocksControl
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
# Clearance on any fixed positive fraction of the remaining depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public lemma duration (u : 0 < q) (m : ℕ) : m < q*(m/q+1) := by
  rw [mul_comm q,← Nat.div_lt_iff_lt_mul u]
  exact Nat.lt_succ_self _

public theorem derivative (a : 0 < A) (b : 1 ≤ B) (l : 1 ≤ L) (v : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c H m}, c ∉ attracting → Shield c H (m/q) B →
      Low c A (period H+m) →
      (∀ z, Earlier c m z → dist (critical (period H) c) c ≤ L*dist (critical (period H) c) z) →
      ‖dyn c (period H)‖ ≤ M := by
  let η := 1/L
  let K := B*10^126
  have y := one_pos.trans_le l
  have d : 1 ≤ K := one_le_mul_of_one_le_of_one_le b (by norm_num)
  have z := one_pos.trans_le d
  have u : 0 < η := one_div_pos.mpr y
  obtain ⟨β,j,k,F⟩ := control u ((div_le_one y).mpr l) q
  refine ⟨33554432*A*K/β,by positivity,?_⟩
  intro c H m s h w e
  have x := Cascade.positive s (period H-1)
  rw [Nat.sub_add_cancel (period_pos H)] at x
  let r := Real.sqrt (dist (critical (period H) c) c/K)
  have o : 0 < r := Real.sqrt_pos.mpr (div_pos x z)
  have t : r^2 = dist (critical (period H) c) c/K := Real.sq_sqrt (by positivity)
  have a₀ : First c (m/q) r := by
    refine ⟨s,o,?_⟩
    intro y i
    rw [t,← mul_div_assoc,div_le_iff₀ z]
    unfold K
    linarith only [h y i]
  have D := t.le.trans (div_le_self x.le d)
  have g := (F a₀ (duration v m) (fence D) a w x
    (fun z i ↦ by rw [show η = 1/L from rfl,one_div,inv_mul_le_iff₀ y]; exact e z i)).slope
  rw [min_eq_left ((mul_le_of_le_one_left (sq_nonneg r) k).trans D),t,← mul_div_assoc,
    div_mul_eq_mul_div,div_le_iff₀ z] at g
  rw [le_div_iff₀ j]
  apply le_of_mul_le_mul_left _ x
  linarith only [g]

end Blocks

end
end MandelbrotArea.Periods.Surgery
