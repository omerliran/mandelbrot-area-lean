module

public import MandelbrotArea.RimReturnPlaneMotionTrap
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
# Exclusion of contracting lag slopes on a parameter disk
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

public theorem disk_flat (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < ε) (q : d < 1) :
    ∀ᶠ v in (L:Filter ι), ∀ a ∈ ball c (d*proximity c (κ₀ v)),
      dist (relativeMap a (I₀ v) (J₁ v) 1) 1 ≤ ε := by
  have H := revisit_flat L s f b₀ t e w
  have X := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0:ℂ) d)).mp (H.mono (closedBall_subset_ball q))
  filter_upwards [w _ one_pos,Metric.tendstoUniformlyOn_iff.mp X ε p] with v g V a o
  have S := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have T : a ∈ sphere c (dist a c / proximity c (κ₀ v)*proximity c (κ₀ v)) := by
    rw [mem_sphere,div_mul_cancel₀ _ S.ne']
  obtain ⟨x,Y,B₁⟩ := scale_sphere s T
  have J : x ∈ closedBall (0:ℂ) d := by
    rw [mem_closedBall,mem_sphere.mp Y,div_le_iff₀ S]
    exact (mem_ball.mp o).le
  rw [← B₁,relative_at_one g.2.first.le,dist_comm]
  exact (V _ J).le

/-- On a uniform fraction of the parameter disk the phase slope
cannot stay below one by any fixed amount, even at a moving parameter.
The fraction is chosen independently of that amount. -/
public theorem no_contraction (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ v in (L:Filter ι),
      ∀ a ∈ ball c (d*proximity c (κ₀ v)),
        1-δ < ‖deriv ((quad a)^[J₁ v-I₀ v]) (critical (I₀ v) a)‖ := by
  obtain ⟨a,r,M,h,_,R,m,H⟩ := sample_family b₀ t e
  have P : 0 < M := by linarith only [m]
  let d := min a (1/8)
  have D : 0 < d := by unfold d; positivity
  have A : d ≤ 1/8 := min_le_right ..
  have O : d < 1 := by linarith only [A]
  refine ⟨d,D,O,?_⟩
  intro δ u g
  obtain ⟨ρ,z,p,q,F⟩ := trap_radius R P u g
  obtain ⟨n,_,G⟩ := mobile_zeros L s f b₀ t e w p
  filter_upwards [G,w _ h,disk_flat L s f b₀ t e w q O] with v Y J E y b
  have U := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have C := H s J.1 J.2 h le_rfl
  have W : y ∈ ball c (a*proximity c (κ₀ v)) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left ..) U.le) b
  have V : y ∈ closedBall c (proximity c (κ₀ v)/8) :=
    closedBall_subset_closedBall (by linarith only [mul_le_mul_of_nonneg_right A U.le])
      (ball_subset_closedBall b)
  have l := gap_clear c (κ₀ v) y
    (ball_subset_ball (mul_le_of_le_one_left U.le O.le) b)
    _ (Nat.lt_succ_of_le (J.2.first.le.trans J.2.last))
  rw [← relative_center l]
  exact F (C.slices _ W) (C.bound _ W) (E _ b) (Y _ V)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
