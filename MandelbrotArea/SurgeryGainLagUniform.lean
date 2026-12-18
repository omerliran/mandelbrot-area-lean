module

public import MandelbrotArea.SurgeryRootFloorCross
public import MandelbrotArea.SurgeryEarly
public import MandelbrotArea.RescaleMarginBlock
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
# Uniform motion of all sufficiently early critical values on a center-free disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace GainLag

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
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open LastDisk
open Margins

public theorem uniform (s : InfiniteReturns c) (e : 0 < ε) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ {n j : ℕ} {d : ℝ},
      0 < d → d < η → Schottky.clear c (2*d) n → 0 < j → j+N < n →
      ∀ z ∈ closedBall c (d/2), dist (critical j z) (critical j c) < ε := by
  obtain ⟨B,b,F⟩ := Margins.short_bound s.exceptional_mem (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨δ,v,o⟩ := image_or_small b (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) e
  obtain ⟨η,N,t,k⟩ := uniform_targets s.exceptional_mem.1 v B
  refine ⟨η,N,t,?_⟩
  intro n j d p l u a r z m
  let f := fun w : ℂ ↦ c+(d:ℂ)*w
  have A : AnalyticOnNhd ℂ f disk :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have M : MapsTo f disk (ball c d) := by
    intro x h
    rw [mem_ball,dist_eq_norm,show f x = c+(d:ℂ)*x from rfl,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp h)
  have U (i) (q : 0 < i) (y : i < n) (w) (W : w ∈ disk) : ‖critical i (f w)‖ ≤ B :=
    F p (by norm_num at *;exact u) q y _ (ball_subset_ball (by linarith only [p]) (M W))
  have G := o (fun w ↦ critical j (f w))
    (fun w h ↦ ((critical_entire _).analyticAt _).comp (A w h)) (U j a (by omega))
  have Z : f 0 = c := by simp [f]
  simp only [Z] at G
  rcases G with G|G
  · obtain ⟨x,h,i,I,g⟩ := k _ (Visits.orbit_frontier s j)
    obtain ⟨w,H,rfl⟩ := G h
    have Y := g _ (ball_subset_ball l.le (M H))
    rw [point_critical] at Y
    exact (Y.not_ge (U _ (by omega) (by omega) w H)).elim
  have J : f ((z-c)/(d:ℂ)) = z := by
    unfold f
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]
  apply (show dist (critical j (f ((z-c)/(d:ℂ)))) (critical j c) < ε from
    G _ (by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm,
      div_le_iff₀ p]; linarith only [mem_closedBall.mp m])).trans_eq' (by rw [J])

end GainLag

end
end MandelbrotArea.Periods.Surgery
