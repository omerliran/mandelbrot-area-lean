module

public import MandelbrotArea.RimReturnPlaneMotionPowerSlope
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
# Uniform bounds for fixed powers of inverse ratios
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
open Powers (model model_analytic)

public lemma small_power (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ((1-δ)*(1-δ))⁻¹^n ≤ 2 := by
  have h : Tendsto (fun x : ℝ ↦ ((1-x)*(1-x))⁻¹^n) (𝓝 0) (𝓝 1) := by
    have j : ContinuousAt (fun x : ℝ ↦ ((1-x)*(1-x))⁻¹^n) 0 := by fun_prop (disch := norm_num)
    simpa using j.tendsto
  have h₁ := h.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have e₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have e₂ : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 :=
    (gt_mem_nhds one_pos : Iio (1:ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds
  obtain ⟨d,p,q,j⟩ := (e₁.and (e₂.and
    (h₁.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))).exists
  exact ⟨d,p,q,j.le⟩

/-- All fixed powers of the inverse model ratio obey the same
eventual upper bound, on the same disk. -/
public theorem power_disk (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ n : ℕ, ∀ᶠ v in (L:Filter ι),
      ∀ a ∈ ball c (d*proximity c (κ₀ v)), ‖model (I₀ v) a / model (J₁ v) a‖ ^ n ≤ 2 := by
  obtain ⟨d,p,q,H⟩ := no_contraction L s f b₀ t e w
  refine ⟨d,p,q,?_⟩
  intro n
  obtain ⟨δ,y,z,W⟩ := small_power n
  filter_upwards [H δ y z,disk_flat L s f b₀ t e w y q,w _ one_pos] with v E G g a u
  have S := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have C : Schottky.clear c (d*proximity c (κ₀ v)) (κ₀ v+1) :=
    fun b x ↦ gap_clear _ _ _ (ball_subset_ball (mul_le_of_le_one_left S.le q.le) x)
  have l := g.2.first.le.trans g.2.last
  rw [model_reverse g.2.first.le (C a u _ (Nat.lt_succ_of_le l)) (model_clear C u l)]
  have X := G a u
  rw [dist_comm,dist_eq_norm] at X
  have V : 1-δ ≤ ‖relativeMap a (I₀ v) (J₁ v) 1‖ := by
    have U := norm_sub_norm_le (1:ℂ) (relativeMap a (I₀ v) (J₁ v) 1)
    rw [norm_one] at U
    linarith only [U,X]
  have i := sub_pos.mpr z
  apply le_trans _ W
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (mul_pos i i) (mul_le_mul (E _ u).le V i.le (norm_nonneg _))

public theorem neutral_power (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      (L:Filter ι) (𝓝 1)) (n : ℕ) :
    Tendsto (fun v ↦ ‖model (I₀ v) c / model (J₁ v) c‖ ^ n) (L:Filter ι) (𝓝 1) := by
  have h := (revisit_flat L s f b₀ t e w).tendsto_at (mem_ball_self one_pos)
  have U : Tendsto (fun v ↦ ‖relativeMap c (I₀ v) (J₁ v) 1‖) (L:Filter ι) (𝓝 1) := by
    have G := h.norm
    simp only [norm_one,relativeVisit,atScale,mul_zero,add_zero] at G
    apply G.congr'
    filter_upwards [w _ one_pos] with v g
    rw [relative_at_one g.2.first.le]
  have J := ((Z.mul U).inv₀ (by norm_num)).pow n
  simp only [one_mul,inv_one,one_pow] at J
  apply J.congr'
  filter_upwards [w _ one_pos] with v g
  rw [model_reverse g.2.first.le (s.no_center _) (mul_ne_zero
    (no_short_of_out s.exceptional_mem.2 _).nonzero (s.no_center _))]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
