module

public import MandelbrotArea.RimReturnPlaneExchangeSpeed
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
# An isolated first and second visit automatically have derivative floors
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {β₀ : ℕ → ℂ}

public lemma packet (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k j : ℕ},
    InfiniteReturns c → Shielded c k B → j ≤ k → ‖Moment.point c k j‖ ≤ T →
    ‖dyn c (j+1)‖ ≤ θ → ∃ i < j, ‖dyn c (i+1)‖ ≤ ε ∧
      dist (Moment.point c k i) (Moment.point c k j) ≤ ε := by
  obtain ⟨θ,q,H⟩ := Sweep.Packet.shielded 2 b t p
  refine ⟨θ,q,?_⟩
  intro c k j s h l e v
  have f := norm_pos_iff.mpr (s.no_center k)
  rw [Moment.point,norm_div,div_le_iff₀ f] at e
  obtain ⟨i,_,d,a,x,_⟩ := H s h l v e
  refine ⟨i,by omega,a,?_⟩
  rwa [Moment.point,Moment.point,dist_eq_norm,← sub_div,norm_div,div_le_iff₀ f,
    ← dist_eq_norm]

public theorem floors (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {k i j : ℕ},
    InfiniteReturns c → Shielded c k B → i < j → j ≤ k → Single c k i j σ →
      ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      dist (Moment.point c k i) (Moment.point c k j) ≤ σ/2 →
      η ≤ ‖dyn c (i+1)‖ ∧ η ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨θ,q,H⟩ := packet b t (half_pos p)
  obtain ⟨η,d,V⟩ := packet b t (lt_min (half_pos q) (half_pos (half_pos p)))
  refine ⟨min θ η,lt_min q d,?_⟩
  intro c k i j s h m l S x y w
  have f : θ ≤ ‖dyn c (i+1)‖ := by
    by_contra! F
    obtain ⟨n,u,_,v⟩ := H s h (m.le.trans l) x F.le
    exact (half_lt_self p).not_ge ((S.2 _ (u.trans m) u.ne).trans v)
  refine ⟨(min_le_left _ _).trans f,(min_le_right _ _).trans ?_⟩
  by_contra! F
  obtain ⟨n,u,r,a⟩ := V s h l y F.le
  have g : n ≠ i := by
    intro e
    subst n
    exact (half_lt_self q).not_ge (f.trans (r.trans (min_le_left _ _)))
  linarith only [p,S.2 _ u g,a.trans (min_le_right _ _),w,
    dist_triangle_right (Moment.point c k n) (Moment.point c k i) (Moment.point c k j)]

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
