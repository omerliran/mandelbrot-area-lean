module

public import MandelbrotArea.RimReturnPlaneConcentrationCommon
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# A velocity spike forces recurrent visits without fixed expansion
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Concentration
open Coupling

/-- A point whose velocity accounts for a definite share of the total.
The scale K has units of inverse parameter distance. -/
public structure Spike (c : ℂ) (k l : ℕ) (M K ε : ℝ) : Prop where
  time : l ≤ k
  radius : 1 ≤ M
  position : ‖Moment.point c k l‖ ≤ M
  speed : ε*(1+Real.log M)*K ≤ ‖velocity c l‖

public lemma lower (H : Spike c k l M K ε) (e : 0 < ε) (u : 0 < K) :
    ε*K ≤ ‖velocity c l‖ := by
  have p := Real.log_nonneg H.radius
  linarith only [H.speed,show 0 ≤ ε*Real.log M*K by positivity]

/-- Even a pair far from the spike is excluded if there are only
boundedly many visits in a fixed larger ball up to that pair. -/
public theorem sparse (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (N : ℕ) (p : 0 < R) (o : R ≤ 1)
    (v : 0 < θ) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k i j l : ℕ} {K M : ℝ} {x : ℂ}, Shielded c k B →
      Control c k K θ → Spike c k l M K ε → Duo.Hit c k i j x T δ →
      N < (Moment.visits c k j x R).card := by
  obtain ⟨d,μ,y,a,H⟩ := common s f b v e
  obtain ⟨u,m,F⟩ := cluster_small s f b t N p o a
  obtain ⟨z,n,G⟩ := ExpansionGap.automatic s b (T+1) 0 y
  refine ⟨min u (min 1 (z/2)),by positivity,?_⟩
  intro k i j l K M x U D Q V
  by_contra! J
  have A := V.left.trans (min_le_left ..)
  have P := V.right.trans (min_le_left ..)
  have W := F U ⟨V.first,V.last,V.size,A,P⟩ J
  have Y : Revisit c k i j (T+1) 0 z := by
    have L := V.left.trans (min_le_right ..)
    have L' := V.right.trans (min_le_right ..)
    refine ⟨V.first,V.last,norm_nonneg _,
      post_size (mem_visits.mpr ⟨V.first.le,L⟩) V.size (min_le_left ..),
      post_size (mem_visits.mpr ⟨V.last,L'⟩) V.size (min_le_left ..),?_⟩
    have R₁ := dist_triangle (Moment.point c k j) x (Moment.point c k i)
    rw [dist_comm x] at R₁
    linarith only [R₁,L.trans (min_le_right ..),L'.trans (min_le_right ..)]
  exact Q.speed.not_gt (H U (G U Y) D W l Q.time M Q.radius Q.position)

public theorem expanded (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (w : 1 < A)
    (v : 0 < θ) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k i j l : ℕ} {K M : ℝ}, Shielded c k B →
      Control c k K θ → Spike c k l M K ε → Revisit c k i j T η δ →
      ‖dyn c j‖ < A*‖dyn c i‖ := by
  obtain ⟨d,μ,y,a,H⟩ := common s f b v e
  obtain ⟨u,m,F⟩ := expanding_small s f b t p w a
  obtain ⟨z,n,G⟩ := ExpansionGap.automatic s b T η y
  refine ⟨min u z,by positivity,?_⟩
  intro k i j l K M U D Q V
  by_contra! E
  exact Q.speed.not_gt (H U (G U (V.relax (min_le_right ..))) D
    (F U (V.relax (min_le_left ..)) E) l Q.time M Q.radius Q.position)
end Concentration
end Allowance
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
