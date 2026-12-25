module

public import MandelbrotArea.ExteriorSquareCut
public import MandelbrotArea.SurgeryResponseCompact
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
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

/-!
# A holomorphic limit of normalized directions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Variation
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

open AccessPlane
open MandelbrotArea.Periods.Susceptibility.Phase.Blocks.TestResponse
variable {τ : ℂ} {L : ℂ → ℂ ≃ₜ ℂ} {D₁ : ℂ →L[ℝ] ℂ}

/-- A normalized holomorphic motion by homeomorphisms of the plane. -/
public structure Disk (L : ℂ → ℂ ≃ₜ ℂ) (R : ℝ) : Prop where
  start : ∀ z, L 0 z = z
  point : ∀ z, AnalyticOnNhd ℂ (fun t ↦ L t z) (ball 0 R)

public lemma Disk.join (h : Disk L R) (i : a ∈ ball (0:ℂ) R) : Joined (L a) :=
  ⟨fun t z ↦ L t z,0,R,0,a,mem_ball_self (pos_of_mem_ball i),i,h.point,
    fun t _ ↦ (L t).injective,h.start,fun _ ↦ rfl⟩

public lemma Disk.bound (h : Disk L R) (l : r < R) (v : 0 ≤ r) :
    ∃ C ≥ (1:ℝ), ∀ t ∈ closedBall (0:ℂ) r, ∀ x y z, dist x y ≤ dist x z →
      dist (L t x) (L t y) ≤ C * dist (L t x) (L t z) := by
  obtain ⟨C,p,u⟩ := AccessPlane.uniform l (le_refl 1)
  exact ⟨C,p,fun t i x y z j ↦ u L h.point _ (mem_closedBall_self v) t i x y z
    (by simpa [h.start] using j)⟩

/-- The increment in an imaginary direction divided by the real one. -/
@[expose] public def turn (f : ℂ → ℂ) (x : ℂ) (s : ℝ) :=
  (f (x + s • I) - f x) / (f (x + s • (1:ℂ)) - f x)

@[expose] public def focus : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] (0:ℝ))

@[expose] public def angle (f : ℂ → ℂ) (x : ℂ) :=
  limUnder (focus : Filter ℝ) (turn f x)

public lemma Disk.analytic (h : Disk L R) (x : ℂ) (s : ℝ) :
    AnalyticOnNhd ℂ (fun t ↦ turn (L t) x s) (ball 0 R) := by
  by_cases v : s = 0
  · simp only [turn,v,zero_smul,add_zero,sub_self,zero_div]
    exact analyticOnNhd_const
  intro t i
  exact ((h.point _ _ i).sub (h.point _ _ i)).div
    ((h.point _ _ i).sub (h.point _ _ i))
    (sub_ne_zero.mpr ((L t).injective.ne (by simpa using v)))

public lemma Disk.turn_bound (h : Disk L R) (l : r < R) (v : 0 ≤ r) (x : ℂ) :
    ∃ C, ∀ (s : ℝ) t, t ∈ ball (0:ℂ) r → ‖turn (L t) x s‖ ≤ C := by
  obtain ⟨C,u,p⟩ := h.bound l v
  refine ⟨C,fun s t i ↦ ?_⟩
  by_cases b : s = 0
  · simp only [turn,b,zero_smul,add_zero,sub_self,zero_div,norm_zero]
    exact zero_le_one.trans u
  rw [turn,norm_div,← dist_eq_norm,← dist_eq_norm,div_le_iff₀
    (dist_pos.mpr ((L t).injective.ne (by simpa using b))),dist_comm,dist_comm _ (L t x)]
  apply p t (ball_subset_closedBall i)
  simp [dist_eq_norm]

public theorem Disk.angle (h : Disk L R) (x : ℂ) :
    AnalyticOnNhd ℂ (fun t ↦ Variation.angle (L t) x) (ball 0 R) := by
  intro a i
  obtain ⟨r,u,v⟩ := exists_between (mem_ball.mp i)
  obtain ⟨C,p⟩ := h.turn_bound v (dist_nonneg.trans u.le) x
  have g (s) := (h.analytic x s).differentiableOn.mono (ball_subset_ball v.le)
  have m (t) (j : t ∈ ball (0:ℂ) r) :
      Tendsto (fun s ↦ turn (L t) x s) (focus : Filter ℝ) (𝓝 (Variation.angle (L t) x)) :=
    tendsto_nhds_limUnder (Univalent.cluster focus _ (fun s ↦ p s t j))
  have k := local_limit (Z:=fun s t ↦ turn (L t) x s) (f:=fun t ↦ Variation.angle (L t) x)
    isOpen_ball g p m
  exact (k.differentiableOn (Eventually.of_forall g) isOpen_ball).analyticOnNhd
    isOpen_ball a (mem_ball.mpr u)

end Variation
end
end MandelbrotArea.Periods.Parapuzzle
