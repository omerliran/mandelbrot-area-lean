module

public import MandelbrotArea.RimReturnPlaneContinuationWeight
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
# Matching graphs on all small scales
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo Survivor

public lemma increase (h : heavy c y z n r ε) (p : r ≤ R) : heavy c y z n R ε := by
  obtain ⟨I,a,W,b,q,H⟩ := h
  have f := ball_subset_ball (x:=y) (show 1024*r ≤ 1024*R by linarith)
  refine ⟨I,?_,W,b,q,fun J j u ↦ H J j ?_⟩
  · intro i m
    obtain ⟨t,v⟩ := Finset.mem_filter.mp (a m)
    exact Finset.mem_filter.mpr ⟨t,f v⟩
  intro i e l t d g
  exact u i e l t d (g.imp (fun w ↦ f w) (fun w ↦ f w))

/-- At a clear center every sufficiently small scale works. For each
fixed clearance and probability threshold the bound is uniform over return times. -/
public theorem heavy_inverse [l.NeBot] (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine l c κ₀ B T η)
    (g : o ∈ Reach.clear l c κ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l,
      ∀ d : ℝ, 0 < d → d ≤ r → ∀ z : ℂ, ∀ n : ℕ, 0 < n →
        let u := critical (κ₀ v) c
        let y := (quad c)^[n] z
        y ∈ closedBall (u*o) (‖u‖*d) → Avoid c u z n α →
        (¬∃ G, Lift c G y n (‖u‖*d) ∧ G y = z) →
        heavy c y z n (‖u‖*d) ε := by
  obtain ⟨ρ,p,F⟩ := h.after s b t e g
  obtain ⟨R,v,H⟩ := g
  let r := min R ρ/1025
  have P : 0 < r := by unfold r;positivity
  have E : 1025*r = min R ρ := by unfold r; ring
  have q : 1025*r ≤ ‖o‖ := E.le.trans ((min_le_left _ _).trans H.exists.choose_spec.1)
  refine ⟨r,P,?_⟩
  intro α a ε j
  let δ := min (1/4) (ε/10^25)
  let C := max (10^103) (stretch (1-δ^2)+1)
  have b₀ : 10^103 ≤ C := le_max_left _ _
  have u₀ : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^103) b₀
  have b₁ : 0 < δ := by unfold δ; positivity
  have b₂ : δ ≤ 1/4 := min_le_left _ _
  filter_upwards [F (C/α^2)] with i f d D m z n n₀ u y Y L W
  have Q := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 1025 by norm_num)
  have S := setup s a b₀ (Q.trans q) (Q.trans (E.le.trans (min_le_right _ _))) f rfl Y L
  have N := mul_pos (norm_pos_iff.mpr (s.no_center (κ₀ i))) D
  have E₀ : ∃ X, total c y z n (‖u‖*d) n X ∧ 1/100 < X := by
    by_contra! k
    obtain ⟨G,j,v⟩ := S.of_total N n₀ k
    exact W ⟨G,recenter j N (by rw [dist_self];linarith only [N]),v⟩
  obtain ⟨_,b,u⟩ := E₀
  obtain ⟨I,U,Z,h₀,h₁,h₂⟩ := heavy_of_cost S b u b₁ b₂ (fun i m ↦
    priced a u₀ (le_max_right _ _) (norm_nonneg _) (L i m))
  exact ⟨I,U,Z,h₀,h₁,fun J e a ↦ (h₂ J e a).trans_le
    (by linarith only [show δ ≤ ε/10^25 from min_le_right _ _])⟩

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
