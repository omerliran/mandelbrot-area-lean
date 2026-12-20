module

public import MandelbrotArea.RimReturnPlaneOrderedLastBound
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
# Bounded expansion on early passages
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

public theorem small_uniform [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (h : Duo.Fine l c κ₀ B T η)
    (g : o ∈ Reach.clear l c κ₀) (m : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 1025*r ≤ ε ∧ ∀ α : ℝ, 0 < α → ∀ N : ℕ, ∀ᶠ i in l,
      Works c (κ₀ i) o r α N := by
  obtain ⟨ρ,p,F⟩ := h.after s b t e g
  obtain ⟨R,d,H⟩ := g
  let r := min (min R ε) ρ/1025
  have P : 0 < r := by unfold r;positivity
  have E : 1025*r = min (min R ε) ρ := by unfold r; ring
  have q : 1025*r ≤ ‖o‖ := E.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans H.exists.choose_spec.1))
  refine ⟨r,P,E.le.trans ((min_le_left _ _).trans (min_le_right ..)),?_⟩
  intro α a N
  obtain ⟨A,_,Z⟩ := sufficient b a N
  filter_upwards [F A,h 1 one_pos] with v f w z n n₀
  exact Z s w.1 P q n₀ (fun j g ↦ f j (g.trans (E.le.trans (min_le_right ..))))

/-- Uniformly over all passage lengths, at a point where continuation
fails. The small inner radius does not depend on the clearance or on
the allowed number of intermediate visits. -/
public theorem return_cap (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ failures (L:Filter ι) c κ₀) (u₀ : 0 < ε) :
    ∃ R d : ℝ, 0 < d ∧ d ≤ R ∧ 1025*R ≤ ε ∧ ∀ α : ℝ, 0 < α → ∀ N : ℕ, ∀ᶠ i in (L:Filter ι),
      let u := critical (κ₀ i) c
      ∀ z y : ℂ, ∀ n : ℕ, 0 < n → (quad c)^[n] z = y →
        z ∈ closedBall (u*o) (‖u‖*d) → y ∈ closedBall (u*o) (‖u‖*d) →
        Avoid c u z n α → (prior c y z n (‖u‖*R)).card ≤ N →
        ‖deriv ((quad c)^[n]) z‖ < 10000 ∧
        ∃ G, Lift c G y n (250*(‖u‖*R)) ∧ G y = z := by
  obtain ⟨R,p,l₁,H⟩ := small_uniform s b t e h g.1 u₀
  obtain ⟨ρ,v,K⟩ := all_points L s b t e h g
  let r := min (min ρ (R/1024)) (R^2/(‖o‖+1))
  have a : 0 < r := by unfold r;positivity
  have A := (min_le_left (min ρ (R/1024)) (R^2/(‖o‖+1)))
  have X : 1024*r ≤ R := by unfold r;linarith only [A,min_le_right ρ (R/1024)]
  have E : r*‖o‖ ≤ R^2 := by
    have l := (le_div_iff₀ (by positivity : 0 < ‖o‖+1)).mp
      (show r ≤ R^2/(‖o‖+1) from min_le_right ..)
    linarith only [l,a]
  refine ⟨R,r/2,half_pos a,by linarith only [a,X],l₁,?_⟩
  intro α u N
  filter_upwards [H α u N,last_future L s b t e h g a,K r a (A.trans (min_le_left ..)) (N+1)]
    with i W F J U z y n n₀ j m w k q
  have P : 0 < ‖U‖ := norm_pos_iff.mpr (s.no_center _)
  obtain ⟨w₀,Y,Z⟩ := F
  obtain ⟨G,a₀,f⟩ := W.lift n₀ j (mem_closedBall.mpr
    ((mem_closedBall.mp w).trans (mul_le_mul_of_nonneg_left (by linarith only [a,X]) P.le))) k q
  refine ⟨?_,G,a₀,f⟩
  rw [← f] at m q ⊢
  rw [← mul_div_assoc] at m w
  have B₀ : 1024*(‖U‖*r) ≤ ‖U‖*R := by
    linarith only [mul_le_mul_of_nonneg_left X P.le]
  have E₀ : ‖U‖*r * ‖U*o‖ ≤ (‖U‖*R)^2 := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left E (sq_nonneg ‖U‖)]
  exact last_bound (mul_pos P a) B₀ E₀ a₀ w m Y Z q J

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
