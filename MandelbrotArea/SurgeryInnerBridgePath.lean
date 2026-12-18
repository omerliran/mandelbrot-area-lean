module

public import MandelbrotArea.SurgeryInnerBridgeHits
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
# A uniform dynamic corridor even for small displacements
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

public theorem path (H : ℝ) (m : 0 ≤ M) :
    ∃ K η : ℝ, 2 ≤ K ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ {p : MeetingAt}, p.H = H → All p M → p.g p.c ≠ p.Q p.c →
        ∀ δ : ℝ, 0 < δ → Crossing
          (Tube (p.Q p.c) (ShiftBridge.marks p.c p.n) K η (dist (p.g p.c) (p.Q p.c)))
          (δ*dist (p.g p.c) (p.Q p.c)) (p.Q p.c) (p.g p.c) := by
  obtain ⟨K,η,t,p,h⟩ := Growth.path M (ShiftBridge.mesh_pos m (by norm_num : 0 < (2:ℝ)) H)
  refine ⟨K,min η 1,t,lt_min p one_pos,min_le_right _ _,?_⟩
  rintro a rfl u e δ o
  by_cases b : Anchored a 2
  · exact ShiftBridge.enlarge le_rfl (min_le_left _ _) (dist_pos.mpr e)
      (h e (coherent_anchor u (by norm_num) b) (ShiftBridge.chart u) _ o)
  apply Crossing.convex (convex_closedBall _ _) (unanchored b t (min_le_right _ _))
    (mul_pos o (dist_pos.mpr e)) (mem_closedBall_self dist_nonneg)
  exact mem_closedBall.mpr le_rfl

public theorem transport (H : ℝ) (m : 0 ≤ L) (a : 0 < ι) (A : ℝ) :
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧ ∀ {p : MeetingAt} {M : ℝ},
      p.H = H → All p L → p.g p.c ≠ p.Q p.c → 0 < M → (∀ i ≤ p.n, M ≤ ‖dyn p.c i‖) →
      (∀ i < p.n, ι * dist (p.g p.c) (p.Q p.c) ≤ ‖critical i p.c‖^2) →
      M ≤ ‖deriv ((quad p.c)^[p.n]) (p.Q p.c)‖ →
      ‖deriv ((quad p.c)^[p.n]) (p.Q p.c)‖ ≤ A*M →
      ‖deriv ((quad p.c)^[p.n]) (p.g p.c)‖ ≤ C*M ∧
      InjOn ((quad p.c)^[p.n]) (ball (p.g p.c) (α * dist (p.g p.c) (p.Q p.c))) := by
  obtain ⟨K,η,k,e,v,g⟩ := path H m
  obtain ⟨C,α,c,r,h⟩ := flow (by linarith only [k] : 1 ≤ K) e v a A
  refine ⟨C,α,c,r,?_⟩
  intro p M y w z P V Z U X
  exact h P V (dist_pos.mpr z) Z U X z
    (fun δ t ↦ (g y w z δ t).mono (fun _ v ↦ ⟨v.1,fun _ l ↦ v.2 _ (mem_insert_of_mem _ l)⟩))

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
