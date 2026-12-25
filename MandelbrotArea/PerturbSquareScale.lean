module

public import MandelbrotArea.PerturbSquareCover
public import MandelbrotArea.PerturbSquareRoot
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
# Disk charts for a moving critical value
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

/-- The translated target is scaled about the moving critical value. -/
public lemma translate (p : 0 < r) (a : ℂ) :
    DiskMap (fun z : ℂ ↦ a+r*z) (ball a r) := by
  have t : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  apply DiskMap.of_bij (fun _ _ ↦ analyticAt_const.fun_add
    (analyticAt_const.fun_mul analyticAt_id))
  refine ⟨?_,fun _ _ _ _ e ↦ mul_left_cancel₀ t (add_left_cancel e),?_⟩
  · intro z m
    simp only [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact mem_ball_zero_iff.mp (Surgery.scale_ball p m)
  intro z m
  refine ⟨(z-a)/r,mem_ball_zero_iff.mpr ?_,by dsimp; rw [mul_div_cancel₀ _ t]; ring⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p,← dist_eq_norm]
  exact mem_ball.mp m

/-- The inverse of the close-to-identity coordinate on a covered disk. -/
public lemma invert (p : 0 < r) (q : r < R) (a : AnalyticOnNhd ℂ f (ball 0 R))
    (i : InjOn f (ball 0 R)) (m : closedBall 0 r ⊆ f '' ball 0 R) (e : f 0 = 0) :
    ∃ φ, DiskMap φ (ball 0 R ∩ f ⁻¹' ball 0 r) ∧ φ 0 = 0 ∧
      ∀ z ∈ disk, f (φ z) = r*z := by
  let h := invFunOn f (ball 0 R)
  have b (w) (v : w ∈ ball (0:ℂ) r) : h w ∈ ball (0:ℂ) R ∧ f (h w) = w :=
    invFunOn_pos (m (ball_subset_closedBall v))
  have d : AnalyticOnNhd ℂ h (ball 0 r) := by
    intro w v
    obtain ⟨z,l,rfl⟩ := m (ball_subset_closedBall v)
    exact inverse_analytic isOpen_ball i l (a z l)
  have j : InjOn h (ball 0 r) :=
    fun x u y v k ↦ (b x u).2.symm.trans ((congrArg f k).trans (b y v).2)
  have y : h '' ball 0 r = ball 0 R ∩ f ⁻¹' ball 0 r := by
    ext x
    constructor
    · rintro ⟨w,v,rfl⟩
      exact ⟨(b w v).1,mem_preimage.mpr (by rwa [(b w v).2])⟩
    rintro ⟨u,v⟩
    exact ⟨f x,v,i (b _ v).1 u (b _ v).2⟩
  refine ⟨Surgery.narrow r h,y ▸ chart_scaled p d j,?_,
    fun z u ↦ (b _ (Surgery.scale_ball p u)).2⟩
  simp only [Surgery.narrow,mul_zero]
  exact i (b _ (mem_ball_self p)).1 (mem_ball_self (p.trans q))
    ((b _ (mem_ball_self p)).2.trans e.symm)

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
