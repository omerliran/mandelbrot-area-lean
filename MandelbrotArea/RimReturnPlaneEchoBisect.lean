module

public import MandelbrotArea.RimReturnPlaneEchoFrame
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
# Cutting a failed interval at an arbitrary time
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

namespace Tangent
open Coupling Concentration

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

namespace Switch
variable {X₆ G₆ Z₆ : ℕ → ℂ} {Φ : ℕ → ℂ → ℂ}
variable {c₀ c₁ t₁ : ℝ}

namespace Active
open Response.Suffix
variable {Ψ : ℕ → ℕ → ℂ → ℂ} {J₇ J₈ L₇ : ℝ}

namespace Echo
open Gap.ContactsAtScale
variable {r₂ s₂ : ℝ}

public lemma map_ball (s : InfiniteReturns c) (a : i ≤ m)
    (I : InjOn ((quad c)^[m-i]) (ball (critical i c) (8*R*‖dyn c i‖))) :
    MapsTo ((quad c)^[m-i]) (ball (critical i c) (R*‖dyn c i‖))
      (ball (critical m c) (8*R*‖dyn c m‖)) := by
  intro z u
  have d := mem_ball.mp u
  have H := (physical_growth ((iterate_entire c (m-i)).mono (subset_univ _))
    I (z:=z) (by linarith only [d])).1
  rw [show (quad c)^[m-i] (critical i c)=critical m c by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel a,← critical_eq],
    (state _ _ _).2.deriv] at H
  have e : ‖dyn c m‖ = ‖(orbit c (critical i c) (m-i)).2‖ * ‖dyn c i‖ := by
    rw [Visits.chain_rule a,norm_mul];rfl
  have r := norm_pos_iff.mpr (s.nonzero m)
  have x := pos_of_mul_pos_left (r.trans_eq e) (norm_nonneg _)
  apply mem_ball.mpr
  rw [e]
  linarith only [H,mul_lt_mul_of_pos_right d x,mul_nonneg
    (dist_nonneg (x:=z) (y:=critical i c)) x.le]

public lemma divide (s : InfiniteReturns c)
    (F : Failure c n i j θ R) (m : ℕ) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ Failure c n a b θ (8*R) ∧ (b ≤ m ∨ m ≤ a) := by
  have q : 0 < R := by
    by_contra! h
    apply F.folded
    rw [ball_eq_empty.mpr (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _))]
    exact injOn_empty _
  have d := ball_subset_ball (mul_le_mul_of_nonneg_right
    (show R ≤ 8*R by linarith only [q]) (norm_nonneg (dyn c i))) (x:=critical i c)
  by_cases Y : j ≤ m ∨ m ≤ i
  · exact ⟨i,j,le_rfl,le_rfl,⟨F.strict,F.bound,F.high,fun Q ↦ F.folded (Q.mono d)⟩,Y⟩
  push Not at Y
  have x := Y.2
  have y := Y.1
  by_cases I : InjOn ((quad c)^[m-i]) (ball (critical i c) (8*R*‖dyn c i‖))
  · refine ⟨m,j,x.le,le_rfl,⟨y,F.bound,fun _ a b ↦ F.high _ (x.le.trans a) b,?_⟩,Or.inr le_rfl⟩
    intro Z
    apply F.folded
    rw [show j-i=j-m+(m-i) by omega,iterate_add]
    exact Z.comp (I.mono d) (map_ball s x.le I)
  exact ⟨i,m,le_rfl,y.le,⟨x,y.le.trans F.bound,
    fun _ a b ↦ F.high _ a (b.trans y),I⟩,Or.inl le_rfl⟩
end Echo
end Active
end Switch
end Riccati
end Signed
end Tangent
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
