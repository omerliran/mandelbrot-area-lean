module

public import MandelbrotArea.PerturbSquareRestore
public import MandelbrotArea.CollarGermPull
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
# Joint continuity gives uniform stability in the original coordinates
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

/-- The perturbed return in the two fixed central charts. -/
@[expose] public def normal (φ ψ f : ℂ → ℂ) := invFunOn ψ disk ∘ f ∘ φ

/-- Passing to a compact parameter tube gives a single error threshold
over the entire closed disk. -/
public lemma uniform (u : DiskMap φ U) (v : DiskMap ψ V) (o : IsOpen V)
    (h : ∀ x ∈ disk, F s (φ x) = ψ (x^2))
    (d : ∀ x ∈ U, ∀ᶠ y : ι × ℂ in 𝓝 (s,x),
      ContinuousAt (uncurry F) y ∧ AnalyticAt ℂ (F y.1) y.2)
    (l : B < 1) (p : 0 < δ) :
    ∀ᶠ t in 𝓝 s, ∀ x ∈ closedBall (0:ℂ) B,
      ContinuousAt (uncurry F) (t,φ x) ∧ AnalyticAt ℂ (F t) (φ x) ∧
      F t (φ x) ∈ V ∧ ‖normal φ ψ (F t) x - x^2‖ ≤ δ := by
  apply DiskIndex.tube (isCompact_closedBall _ _)
  intro x i
  have j : x ∈ disk := closedBall_subset_ball l i
  have m : F s (φ x) ∈ V := by rw [h x j];exact v.bij.mapsTo (disk_square j)
  have k := d _ (u.bij.mapsTo j)
  let P := fun y : ι × ℂ ↦ (y.1,φ y.2)
  have y : ContinuousAt P (s,x) := continuousAt_fst.prodMk
    ((u.analytic x j).continuousAt.comp_of_eq continuousAt_snd rfl)
  have a : ContinuousAt (uncurry F ∘ P) (s,x) :=
    k.self_of_nhds.1.comp_of_eq y rfl
  have r : ContinuousAt (fun y : ι × ℂ ↦ ‖normal φ ψ (F y.1) y.2-y.2^2‖) (s,x) :=
    (((v.inverse _ m).continuousAt.comp_of_eq a rfl).sub (continuousAt_snd.pow 2)).norm
  have b : ‖normal φ ψ (F s) x - x^2‖ < δ := by
    rw [normal,comp_apply,comp_apply,h x j,v.bij.invOn_invFunOn.1 (disk_square j),
      sub_self,norm_zero]
    exact p
  filter_upwards [y.eventually k,a.eventually (o.eventually_mem m),
    r.tendsto.eventually_lt_const b] with z w i n
  exact ⟨w.1,w.2,i,n.le⟩

public lemma ramification (u : DiskMap φ U) (v : DiskMap ψ V) (z : φ 0 = 0)
    (a : AnalyticAt ℂ f (φ 0)) (w : f (φ 0) ∈ V) (e : deriv f 0 = 0) :
    deriv (normal φ ψ f) 0 = 0 := by
  have j := (u.analytic _ Charts.center_mem).differentiableAt
  rw [normal,deriv_comp (h:=f ∘ φ) (0:ℂ) (v.inverse _ w).differentiableAt (a.differentiableAt.comp _ j),
    deriv_comp _ a.differentiableAt j,z,e,zero_mul,mul_zero]

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
