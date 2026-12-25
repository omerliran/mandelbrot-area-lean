module

public import MandelbrotArea.ExteriorSquarePull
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
# A common neighborhood for analytic equations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace AccessPlane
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

open Renorm.Visits.Punctures

/-- Uniform triple control on any compactly contained parameter disk.
The bound does not depend on the motion. -/
public theorem uniform (l : r < R) (u : 1 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ F : ℂ → ℂ ≃ₜ ℂ,
      (∀ z, AnalyticOnNhd ℂ (fun t ↦ F t z) (ball (0:ℂ) R)) →
      ∀ a ∈ closedBall (0:ℂ) r, ∀ b ∈ closedBall (0:ℂ) r, ∀ x y z,
        dist (F a x) (F a y) ≤ B * dist (F a x) (F a z) →
        dist (F b x) (F b y) ≤ C * dist (F b x) (F b z) := by
  have s := sub_pos.mpr l
  let L := 2*r/(R-r)
  have v : Core 0 R r (R-r) L :=
    ⟨s,(sub_add_cancel _ _).le,(mul_div_cancel₀ _ s.ne').ge⟩
  have k := cost_one u L
  refine ⟨cost L B,k,?_⟩
  intro F d a m b n x y z i
  by_cases e : x = y
  · rw [e,dist_self]
    exact mul_nonneg (zero_le_one.trans k) dist_nonneg
  by_cases j : x = z
  · rw [← j,dist_self,mul_zero] at i
    exact ((dist_pos.mpr ((F a).injective.ne e)).not_ge i).elim
  by_cases w : y = z
  · rw [w]
    exact le_mul_of_one_le_left dist_nonneg k
  let f := fun t ↦ (F t x-F t y)/(F t x-F t z)
  have A (t) : F t x-F t z ≠ 0 := sub_ne_zero.mpr ((F t).injective.ne j)
  have h : Omits f 0 R := by
    refine ⟨fun t h ↦ ((d _ _ h).sub (d _ _ h)).div
      ((d _ _ h).sub (d _ _ h)) (A t),?_,?_⟩
    · exact fun t _ ↦ div_ne_zero (sub_ne_zero.mpr ((F t).injective.ne e)) (A t)
    intro t _ h
    exact w ((F t).injective (sub_right_inj.mp ((div_eq_one_iff_eq (A t)).mp h)))
  have t : ‖f a‖ ≤ B := by
    unfold f
    rwa [norm_div,← dist_eq_norm,← dist_eq_norm,
      div_le_iff₀ (dist_pos.mpr ((F a).injective.ne j))]
  have p := v.apply m n h u t
  unfold f at p
  rwa [norm_div,← dist_eq_norm,← dist_eq_norm,
      div_le_iff₀ (dist_pos.mpr ((F b).injective.ne j))] at p

variable {L : ℂ × ℂ → ℂ ≃ₜ ℂ}

public lemma uniform_lines (o : IsOpen D) (m : q ∈ D)
    (d : ∀ z, AnalyticOnNhd ℂ (fun t ↦ L t z) D)
    (k : ∀ z, L q z = z) :
    ∃ C ≥ (1:ℝ), ∀ᶠ t in 𝓝 q, ∀ x y z, dist x y ≤ dist x z →
      dist (L t x) (L t y) ≤ C * dist (L t x) (L t z) := by
  obtain ⟨C,p,u⟩ := uniform (by norm_num : (1:ℝ) < 2) (le_refl 1)
  obtain ⟨r,a,b⟩ := Metric.isOpen_iff.mp o q m
  refine ⟨C,p,?_⟩
  filter_upwards [ball_mem_nhds q (half_pos a)] with t i
  let g := fun s : ℂ ↦ q + s • (t-q)
  have h (s : ℂ) (j : s ∈ ball (0:ℂ) 2) : g s ∈ D := by
    apply b
    rw [mem_ball,dist_eq_norm,show g s - q = s • (t-q) from add_sub_cancel_left _ _,
      norm_smul,← dist_eq_norm]
    nlinarith [mem_ball_zero_iff.mp j,mem_ball.mp i,dist_nonneg (x:=t) (y:=q)]
  have l (z) : AnalyticOnNhd ℂ (fun s ↦ L (g s) z) (ball 0 2) :=
    fun s j ↦ (d _ _ (h s j)).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  intro x y z w
  have j := u (fun s ↦ L (g s)) l 0 (mem_closedBall_self zero_le_one) 1
    (by simp) x y z
  simpa [g,k] using j (by simpa [g,k] using w)

/-- The auxiliary maps are jointly continuous at the base of a
two-parameter motion, by using the same distortion estimate on every line. -/
public theorem joint (o : IsOpen D) (m : q ∈ D)
    (d : ∀ z, AnalyticOnNhd ℂ (fun t ↦ L t z) D)
    (k : ∀ z, L q z = z) (x : ℂ) :
    ContinuousAt (fun p : (ℂ × ℂ) × ℂ ↦ L p.1 p.2) (q,x) := by
  obtain ⟨C,_,t⟩ := uniform_lines o m d k
  have e (z : ℂ) : ContinuousAt (fun p : (ℂ × ℂ) × ℂ ↦ L p.1 z) (q,x) :=
    (d z q m).continuousAt.comp_of_eq continuousAt_fst rfl
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have v : ContinuousAt (fun y ↦ C * dist (L q x) (L q y)) x :=
    (continuousAt_const.dist (L q).continuous.continuousAt).const_mul _
  obtain ⟨y,j,h⟩ := (((v.eventually (gt_mem_nhds
    (show C * dist (L q x) (L q x) < ε by simpa using p))).filter_mono
    (nhdsWithin_le_nhds (s:={x}ᶜ))).and self_mem_nhdsWithin).exists
  have r : x ≠ y := fun q ↦ h q.symm
  have m := (((e x).dist (e y)).const_mul C).add ((e x).dist
    (continuousAt_const (y:=L q x)))
  have a₀ : C * dist (L q x) (L q y) + dist (L q x) (L q x) < ε := by
    rwa [dist_self,add_zero]
  filter_upwards [m.eventually (gt_mem_nhds a₀),continuousAt_fst.eventually t,
    continuousAt_snd.eventually (ball_mem_nhds x (dist_pos.mpr r))] with y₀ l g w
  have z := g x y₀.2 y (by rw [dist_comm x y₀.2];exact (mem_ball.mp w).le)
  exact lt_of_le_of_lt (dist_triangle _ (L y₀.1 x) _) ((add_le_add_left
    (by rw [dist_comm];exact z) _).trans_lt l)

end AccessPlane
end
end MandelbrotArea.Periods.Parapuzzle
