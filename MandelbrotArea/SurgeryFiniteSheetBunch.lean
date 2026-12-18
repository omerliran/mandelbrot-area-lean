module

public import MandelbrotArea.SurgeryFiniteSheetCount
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
# The earliest period still supplies a bounded cluster
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


public theorem Cloud.bunch (U₀ : Cloud c H m δ q) (s : c ∉ attracting) (p : 0 < δ)
    (u : (Circuit.near c (period H) ((1+δ/4)*dist c (central H).val)).card ≤ n) :
    Bunch c H (δ/4) n := by
  have y := center_dist_pos s H
  have e : period H-1+1 = period H := Nat.sub_add_cancel (period_pos H)
  refine ⟨_,Circuit.mem_near.mpr
    ⟨le_rfl,le_mul_of_one_le_left y.le (by linarith only [p])⟩,?_,u,?_,?_⟩
  · exact fun _ j ↦ U₀.nearest.2 _ ((Circuit.mem_near.mp j).1.trans (Nat.le_add_right _ _))
  · intro G j
    rw [e]
    obtain ⟨l,t⟩ := Circuit.mem_near.mp j
    exact U₀.first G l (t.trans_lt (mul_lt_mul_of_pos_right (by linarith only [p]) y))
  intro G j k
  rw [e] at j
  exact Circuit.mem_near.mpr ⟨j,k.le⟩

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
