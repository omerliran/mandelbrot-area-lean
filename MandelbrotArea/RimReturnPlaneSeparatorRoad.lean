module

public import MandelbrotArea.RimReturnPlaneSeparatorBranchPath
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A path of fixed width forced by failure of coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span

/-- A meeting inside a clear disk forces a path avoiding every
terminal preimage of any prescribed bounded derivative, if coverage
fails. The width and the bound on the path precede that prescription. -/
public theorem road (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (x₀ : 1 ≤ A) :
    ∃ K d : ℝ, 2 ≤ K ∧ 0 < d ∧ ∀ C : ℝ, 0 < C →
      ∀ᶠ n : ℕ in atTop, ∀ {a : ℂ} {R : ℝ} {m i j : ℕ} {Z : ℂ → ℂ},
        0 < R → Schottky.clear c R (n+1) → i ≤ n → m ≤ n → j ≤ m →
        (1+δ)*dist a c ≤ R →
        (∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B*dist y c) →
        (∀ h ≤ m+1, ∀ z, (quad c)^[h] z = 0 →
          ‖critical i c‖ ≤ A*dist (critical i c) z) →
        Pull c R (j+1) Z → Z a = critical i a →
        dist (Z c) (critical i c) ≤ K*‖critical i c‖ ∧
          ∀ ε : ℝ, 0 < ε →
            Rescaling.Growth.Crossing (Rescaling.Growth.Tube (critical i c)
              (poles c m C) K d (dist (Z c) (critical i c)))
              (ε*dist (Z c) (critical i c)) (critical i c) (Z c) := by
  obtain ⟨H,β,h,p,q,V⟩ := radii d₀
  obtain ⟨L,l,G⟩ := initial_comparison d₀ b
  let N := max A (max (Punctures.cost (2*H) L*Span.thickness H+1)
    (Punctures.cost (2*H) A))
  have a₀ : A ≤ N := le_max_left ..
  have a₁ := x₀.trans a₀
  obtain ⟨K,d,k,o,J⟩ := branch_path a₁ p q
  refine ⟨max K (N+1),d,k.trans (le_max_left ..),o,?_⟩
  intro C g
  filter_upwards [free_unbounded s.exceptional_mem.2 f
    (show 0 < δ/4 by positivity) b g] with n T
  intro a R m i j Z v u I M E D W P z Z₀
  obtain ⟨r,t,D₀,t₀,t₁,r₀,e,y,X,Q,Q₁,Q₂⟩ := V R v
  have B₁ : a ∈ closedBall c (β*t) := mem_closedBall.mpr
    (((le_div_iff₀' (by positivity : 0 < 1+δ)).mpr D).trans Q₂)
  have B₂ := closedBall_subset_ball (mul_lt_of_lt_one_left t₀ q) B₁
  have F : ∀ Y ∈ branches c R C m, ∀ x ∈ ball c r, critical i x ≠ Y x := by
    intro Y U x l H
    have S := (mul_le_mul_of_nonneg_left (mem_ball.mp l).le
      (show 0 ≤ 1+δ/4 by positivity)).trans Q₁
    exact (T v u S I M W U.1 H.symm).not_ge U.2
  have L₀ := (G s.exceptional_mem.2 v u D I (E.trans M) W z Z₀).2
  have R₀ : ∀ x ∈ ball c t, ‖Z x/critical i x‖ ≤ N := fun x j ↦
    (marked_ratio s.exceptional_mem.2 v u e y h X l I (E.trans M) z L₀ j).trans
      ((le_max_left ..).trans (le_max_right ..))
  have R₁ := branch_frame v u I M (E.trans M) z Z₀ (ball_subset_ball t₁.le B₂)
    r₀ t₀ t₁ (show Punctures.Core c r t D₀ (2*H) from ⟨Q.pos,Q.room,Q.scale⟩)
    x₀ (P _ le_rfl) F
  have Y : ‖critical i c‖ ≤ N*dist (Z c) (critical i c) := by
    rw [dist_comm]
    exact (P _ (Nat.succ_le_succ E) _ (z.ends _ (mem_ball_self v))).trans
      (mul_le_mul_of_nonneg_right a₀ dist_nonneg)
  have Z₁ := J (C:=C) v u I M t₀ (t₁.le.trans r₀) B₁
    (z.ana.mono (ball_subset_ball (t₁.le.trans r₀))) Z₀ R₀ Y (by
      intro Y i
      obtain ⟨h,W⟩ := R₁ _ i
      refine ⟨h,?_⟩
      intro x j
      obtain ⟨a,b,c⟩ := W _ j
      exact ⟨a,b,c.trans ((le_max_right ..).trans (le_max_right ..))⟩)
  constructor
  · have V₀ := R₀ c (mem_ball_self t₀)
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at V₀
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans ((by linarith only [V₀] :
      ‖Z c‖+‖critical i c‖ ≤ (N+1)*‖critical i c‖).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  intro ε j₀ S S₀ H₀
  have A₀ : Rescaling.Growth.Tube (critical i c) (poles c m C) K d
      (dist (Z c) (critical i c)) ⊆ Rescaling.Growth.Tube (critical i c)
      (poles c m C) (max K (N+1)) d (dist (Z c) (critical i c)) :=
    fun _ w ↦ ⟨w.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg),w.2⟩
  exact Z₁ ε j₀ S S₀ fun _ a _ b ↦ H₀ _ (A₀ a) _ (A₀ b)

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
