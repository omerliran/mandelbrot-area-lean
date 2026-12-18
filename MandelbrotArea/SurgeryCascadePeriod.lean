module

public import MandelbrotArea.SurgeryCascadeTube
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# No derivative record is needed at the lag after a young marked center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


open Younger

public theorem period_bound (p : 0 < δ) (a : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c H m}, c ∉ attracting → Only c H δ m →
      m < period H → Low c A (period H+m) → ‖dyn c (period H)‖ ≤ B := by
  let L := 2/δ
  let K := Younger.scale L
  let η := 1/K^2
  have b : 1 ≤ K := Younger.scale_one L
  have q := one_pos.trans_le b
  have e : 0 < η := by unfold η; positivity
  have o : η ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ b)
  refine ⟨4096*A*(K*10^126)/η^2,by positivity,?_⟩
  intro c H m s y j u
  let W := y.window s p j
  have v := W.tube
  have t (z) (l : Earlier c m z) := (W.avoid l).1
  have k := positive s (period H-1)
  rw [Nat.sub_add_cancel (period_pos H)] at v t k
  exact derivative s a e o b k t v u

end Cascade

end
end MandelbrotArea.Periods.Surgery
