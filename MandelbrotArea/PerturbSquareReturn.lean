module

public import MandelbrotArea.PerturbSquareLock
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
/-!
# Uniform stability with fixed buffer and target
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- A fixed smaller buffer and fixed target suffice for all returns with
small error on a prescribed compact subdisk. -/
public theorem return_map (u : DiskMap φ U) (v : DiskMap ψ V) (z : φ 0 = 0)
    (o : IsOpen U) (k : IsCompact (closure U))
    (p : 0 < r) (q : r < R) (b : R < B) (t : B < 1)
    (j : closure U ⊆ ψ '' ball 0 K) (m : K < r^2) :
    ∃ δ > 0, ∀ f : ℂ → ℂ, f 0 ∈ U → deriv f 0 = 0 →
      (∀ x ∈ closedBall 0 B, AnalyticAt ℂ f (φ x) ∧
        f (φ x) ∈ V ∧ ‖normal φ ψ f x - x^2‖ ≤ δ) →
      let W := φ '' ball 0 R
      closure (W ∩ f ⁻¹' U) ⊆ W ∧ QuadraticLike f (W ∩ f ⁻¹' U) U := by
  obtain ⟨δ,e,i⟩ := stable p q b
  have r₁ : r^2 < 1 := by nlinarith
  let η := min δ (min (r^2-K) (1-r^2))
  have y : 0 < η := lt_min e (lt_min (sub_pos.mpr m) (sub_pos.mpr r₁))
  refine ⟨η,y,?_⟩
  intro f h l d
  let g := normal φ ψ f
  have a : AnalyticOnNhd ℂ g (ball 0 B) := by
    intro x w
    obtain ⟨a₀,v₀,_⟩ := d x (ball_subset_closedBall w)
    exact (v.inverse _ v₀).comp_of_eq (a₀.comp (u.analytic _ (ball_subset_ball t.le w))) rfl
  obtain ⟨a₀,v₀,c₀⟩ := d 0 (mem_closedBall_self (p.trans (q.trans b)).le)
  have c : ‖g 0‖ ≤ η := by simpa [g] using c₀
  have α : ball 0 K ⊆ ball (g 0) (r^2) := by
    apply ball_subset_ball'
    rw [dist_zero_left]
    linarith [(le_min_iff.mp (le_min_iff.mp c).2).1]
  have β : ball (g 0) (r^2) ⊆ disk := by
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith [(le_min_iff.mp (le_min_iff.mp c).2).2]
  have γ := j.trans (image_mono α)
  have w := (buffer u (b.trans t)).2.2
  obtain ⟨i₀,i₁⟩ := i g a (ramification u v z a₀ v₀ l)
    (fun x n ↦ (d x (ball_subset_closedBall n)).2.2.trans (min_le_left _ _))
  have r₀ (x) (n : x ∈ ball (0:ℂ) R) := d x (ball_subset_closedBall (ball_subset_ball b.le n))
  have a₁ : AnalyticOnNhd ℂ f (φ '' ball 0 R) := by
    rintro _ ⟨x,n,rfl⟩
    exact (r₀ x n).1
  have r₂ := restore u v z p q (b.trans t) β (w.trans (subset_closure.trans γ)) a₁
    (fun x n ↦ invFunOn_pos (v.bij.surjOn (r₀ x n).2.1)) i₀ i₁
  exact lock u o k w γ h r₂.1 r₂.2

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
