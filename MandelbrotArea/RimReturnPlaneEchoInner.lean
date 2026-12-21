module

public import MandelbrotArea.RimReturnPlaneEchoNarrow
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
# The same strong pair localizes failure at all subdivisions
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

/-- The expansion per bisection is explicit. Only the starting value
of the complex sum and the variation on the interval need to be read. -/
public structure Inner (c : ℂ) (n m N q : ℕ) (θ : ℝ) : Prop where
  exists_interval : ∃ a b : ℕ, N*(m+1) ≤ a ∧ b+N*(m+1) ≤ n ∧
    Failure c n a b θ (8^q*(64*(‖critical n c‖^2/θ))) ∧
    2^q*(weights c (b-1)-weights c a) ≤ weights c n

public theorem localize (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ C) (o : 1 ≤ N) (p : 0 < θ) :
    ∃ A T η ε d : ℝ, C ≤ A ∧ 1 ≤ T ∧ 0 < η ∧ 0 < ε ∧ 0 < d ∧
      ∀ {n : ℕ}, Shielded c n B → ‖critical n c‖ < d →
        (∃ i j, Failure c n i j θ (‖critical n c‖^2/θ)) →
        ∃ m h, Frame c n m h N A (max 1 (64/θ)) T η ε ∧ ∀ q, Inner c n m N q θ := by
  let L := max 1 (64/θ)
  have l : 1 ≤ L := le_max_left ..
  obtain ⟨K,α,β,d,_,_,_,e,H⟩ := frame s f b t l o
  let A := max C K
  have v : C ≤ A := le_max_left ..
  obtain ⟨T,η,ε,w,y,u,z,x,F⟩ := frame s f b (t.trans v) l o
  refine ⟨A,T,η,ε,min d w,v,y,u,z,lt_min e x,?_⟩
  intro n U D E
  obtain ⟨m,h,V⟩ := F U (D.trans_le (min_le_right ..))
  obtain ⟨j,i,Q⟩ := H U (D.trans_le (min_le_left ..))
  have W : N*(m+1) < j := by
    by_contra! Y
    exact (V.sides.away j Y).not_ge (Q.split.early.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  have a := norm_pos_iff.mpr (s.no_center n)
  have Y : 64*(‖critical n c‖^2/θ) ≤ L*‖critical n c‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 64/θ ≤ L from le_max_right ..)
      (sq_nonneg _))
    exact le_of_eq (by ring)
  obtain ⟨i₀,j₀,G⟩ := E
  obtain ⟨a₁,b₁,_,_,I,J,P⟩ := middle s Q G (by positivity) Y
  have r := Q.split.time
  have m₀ := Q.split.prior
  have X : j+1 ≤ N*(j+1) := Nat.le_mul_of_pos_left _ o
  refine ⟨m,h,V,fun q ↦ ?_⟩
  obtain ⟨u,v,S,B₀,H₀,M⟩ := narrow s P q
  exact ⟨⟨u,v,by omega,by omega,H₀,M.trans ((sub_le_self _ (weights_pos c a₁).le).trans
    (weights_mono c (by omega)))⟩⟩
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
