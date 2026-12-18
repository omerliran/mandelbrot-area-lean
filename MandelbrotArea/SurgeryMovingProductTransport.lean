module

public import MandelbrotArea.SurgeryPrefixPackingCoverage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Weighting each possible obstruction by the size of its own critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MovingProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking

public theorem transport (H : ℝ) (m : 0 ≤ L) (a : 0 < ι) :
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧ ∀ {p : MeetingAt} {M : ℝ},
      p.H = H → All p L → p.g p.c ≠ p.Q p.c → 0 < M →
      (∀ i k, i+k < p.n → ι * dist (p.g p.c) (p.Q p.c) * M ≤
        ‖critical k p.c‖^2 * ‖dyn p.c i‖) →
      M = ‖deriv ((quad p.c)^[p.n]) (p.Q p.c)‖ →
      ‖deriv ((quad p.c)^[p.n]) (p.g p.c)‖ ≤ C*M ∧
      InjOn ((quad p.c)^[p.n]) (ball (p.g p.c) (α * dist (p.g p.c) (p.Q p.c))) := by
  obtain ⟨K,η,k,e,v,g⟩ := InnerBridge.path H m
  obtain ⟨C,α,c,r,h⟩ := flow_product (by linarith only [k] : 1 ≤ K) e v a 1
  refine ⟨C,α,c,r,?_⟩
  intro p M y w z P V U
  exact h P (dist_pos.mpr z) V U.le (by rw [one_mul,U]) z
    (fun δ t ↦ (g y w z δ t).mono (fun _ v ↦ ⟨v.1,fun _ l ↦ v.2 _ (mem_insert_of_mem _ l)⟩))

end MovingProduct

end
end MandelbrotArea.Periods.Surgery
