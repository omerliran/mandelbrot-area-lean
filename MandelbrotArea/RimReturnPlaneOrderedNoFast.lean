module

public import MandelbrotArea.RimReturnPlaneOrderedPowers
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
# No quick returns at any residual point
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}

open Continuation Duo

/-- At every point outside the two open regions, a close return with
fixed clearance needs arbitrarily many intermediate visits. -/
public theorem no_fast (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ residual (L:Filter ι) c κ₀)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (u₀ : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ 1025*R ≤ ε ∧ ∀ α : ℝ, 0 < α → ∃ d : ℝ, 0 < d ∧ d ≤ R ∧ ∀ N : ℕ,
      ∀ᶠ i in (L:Filter ι), let u := critical (κ₀ i) c
        ∀ z y : ℂ, ∀ n : ℕ, 0 < n → (quad c)^[n] z = y →
          z ∈ closedBall (u*o) (‖u‖*d) → y ∈ closedBall (u*o) (‖u‖*d) →
          Avoid c u z n α → N < (prior c y z n (‖u‖*R)).card := by
  obtain ⟨R,P,j₁,W⟩ := small_uniform s b t e h g.1 u₀
  let X := R^2/(‖o‖+1)
  have x : 0 < X := by unfold X; positivity
  obtain ⟨r,d₀,p,u,Y,H⟩ := return_cap L s b t e h ⟨g.1,fun a ↦ g.2 (Or.inl a)⟩ (lt_min P x)
  have l := p.trans_le u
  have a := Y.trans (min_le_left ..)
  have y₁ : 1024*r ≤ R := by linarith only [a,l]
  have m : r*‖o‖ ≤ R^2 := by
    have A : r ≤ R^2/(‖o‖+1) := le_trans (by linarith only [l]) (Y.trans (min_le_right ..))
    linarith only [(le_div_iff₀ (by positivity)).mp A,l]
  let δ := min d₀ (r/128)
  have D : 0 < δ := by unfold δ; positivity
  have E : δ ≤ r/128 := min_le_right ..
  let K := (R + 16*(‖o‖+R))/R
  have B₀ : R + 16*(‖o‖+R) ≤ K*R := by unfold K; rw [div_mul_cancel₀ _ P.ne']
  have k₀ : 1 ≤ K := (one_le_div P).mpr (by linarith only [P,norm_nonneg o])
  refine ⟨R,P,j₁,?_⟩
  intro α h₀
  obtain ⟨M,Z⟩ := duration_bound L s q (fun z ↦ g.2 (Or.inr z)) l (half_pos (half_pos h₀))
  let d := δ / K^(M+1)
  have K₀ : 0 < K := lt_of_lt_of_le one_pos k₀
  have d₁ : 0 < d := by unfold d;positivity
  have d₂ : d ≤ δ := div_le_self D.le (one_le_pow₀ k₀)
  have d₃ : d ≤ R := by linarith only [l,a,E,d₂]
  refine ⟨d,d₁,d₃,?_⟩
  intro N
  filter_upwards [Z,W α h₀ N,H _ (half_pos h₀) ((M+1)*(N+1))]
    with i J T₁ S U z y n n₀ j w v h₁
  by_contra! L₁
  obtain ⟨G,G₀,F⟩ := T₁.lift n₀ j
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left d₃ (norm_nonneg _)) v) h₁ L₁
  rw [← F] at w h₁ L₁
  apply J n n₀
  intro k g₀
  have Q : d*K^(k+1) ≤ δ := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ k₀ (Nat.succ_le_succ g₀)) d₁.le).trans
    unfold d
    rw [div_mul_cancel₀ _ (by positivity)]
  have C : Capped c U o r d₀ (α/2) ((M+1)*(N+1)) := S
  have C₁ : Capped c U o r δ (α/2) ((k+1)*(N+1)) := by
    intro z y n n₀ j w v h₂ h₃
    exact C.shrink (min_le_left d₀ (r/128)) _ _ _ n₀ j w v h₂
      (h₃.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ g₀)))
  exact safe_run (s.no_center _) l d₁ y₁ m k₀ B₀ Q E G₀ v w h₁ L₁ C₁ (Nat.succ_pos _)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
