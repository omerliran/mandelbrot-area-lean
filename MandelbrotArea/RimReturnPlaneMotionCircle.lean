module

public import MandelbrotArea.RimReturnPlaneMotionLate
public import MandelbrotArea.RimReturnPlaneMotionWorking
public import MandelbrotArea.RimReturnPlaneMotionBasis
public import MandelbrotArea.RimReturnPlaneMotionMoving
public import MandelbrotArea.RimReturnPlaneMotionShadow
public import MandelbrotArea.RimReturnPlaneMotionAffordable
public import MandelbrotArea.RescaleCrossingGrowth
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
# Coverage at expanding visits with motion on circles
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
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- At every sufficiently small relative scale one can find a circle
on which the first displacement is bounded away from zero. -/
@[expose] public def CircleMotion (l : Filter ι) (c : ℂ) (κ I J : ι → ℕ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ v in l, ∃ R : ℝ, 0 < R ∧
    R ≤ D * proximity c (κ v) ∧ ∀ a ∈ sphere c R, θ ≤ dist (relativeMap a (I v) (J v) 1) 1

/-- Moving the marked value on small circles suffices for coverage
at any uniformly expanding revisit. -/
public theorem circle_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (a : ∀ᶠ v in (L:Filter ι),
      1+2*δ ≤ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
    (f : CircleMotion (L:Filter ι) c κ₀ I₀ J₁) : Ample c := by
  obtain ⟨d,ρ,M,d₀,d₁,ρ₀,M₀,F⟩ := sample_family b₀ t e
  have M₁ : 0 < M := by linarith only [M₀]
  obtain ⟨u,r,K,u₀,u₁,r₀,r₁,K₀,G⟩ := working_disk p ρ₀ M₁
  obtain ⟨m,b,C,_,b₁,b₂,C₀,H⟩ := moving_landing L s b₀ t e p w a
    (by positivity : 0 < r/4) (by linarith only [r₁])
  obtain ⟨θ,θ₀,J⟩ := f (min (u*d) (b/2)) (by positivity)
  obtain ⟨n,N⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 1+δ by linarith only [p])).const_mul_atTop θ₀).eventually
      (eventually_gt_atTop (2*r))).exists
  rw [mul_comm θ] at N
  have V : ∀ᶠ v in (L:Filter ι), ∀ k ∈ Iic (n+1),
      dist (sample (I₀ v) (J₁ v) k c) 1 ≤ r/4 :=
    (eventually_all_finite (finite_Iic _)).mpr fun k _ ↦
      (Metric.tendsto_nhds.mp (sample_limit s b₀ t e w k) _ (by positivity)).mono
        fun _ x ↦ x.le
  have U := Metric.tendsto_nhds.mp (sample_limit s b₀ t e w 1)
    _ (by positivity : 0 < δ*r/4)
  by_contra Y
  have A := free_pos (by norm_num : (1:ℝ) ≤ 3)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b₀)
  have X := (visit_late s b₀ w).eventually (late_center Y
    (by unfold price; positivity : 0 < price (freeCost 3 (T^2*B)) K C M r (n+1)))
  obtain ⟨v,⟨y,z⟩,a₀,⟨W,B₁⟩,⟨R,R₀,R₁,R₂⟩,V₁,U₁,X₁⟩ :=
    ((w d d₀).and (a.and (H.and (J.and (V.and (U.and X)))))).exists
  have Q := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have R₃ := R₁.trans (mul_le_mul_of_nonneg_right (min_le_right ..) Q.le)
  have R₄ := R₁.trans (mul_le_mul_of_nonneg_right (min_le_left ..) Q.le)
  rw [mul_assoc] at R₄
  rw [sample,one_mul,Nat.add_sub_of_le z.first.le,← relative_at_one z.first.le] at U₁
  obtain ⟨D,E,O⟩ := G (F s y z d₀ le_rfl)
    (by rw [relative_center (s.no_center _)]; exact a₀) U₁.le R₄
  obtain ⟨x,x₀,x₁⟩ := affordable s b₀ t y z r₀ r₁ M₀ K₀ R₀
    (by linarith only [R₃,mul_le_mul_of_nonneg_right b₂ Q.le,Q])
    (by linarith only [R₃]) B₁ D E O R₂ N V₁
  apply (X₁ _ x₀).not_ge x₁
  rw [Nat.succ_mul]
  omega

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
