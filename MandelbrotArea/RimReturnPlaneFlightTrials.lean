module

public import MandelbrotArea.RimReturnPlaneFlightTail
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
# The tail gap test with a different threshold at each resolution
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
variable {β₀ : ℕ → ℂ}

variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

/-- The resolution and the depth of the preimage test are fixed
before the tolerance in the collision test. -/
@[expose] public def Sparse (c : ℂ) (B : ℝ) (S₀ : ℝ → ℕ → Prop) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ A ≥ B, ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℕ, S₀ ε k → TailAt c k t A ε

public theorem eventually_via (s : InfiniteReturns c) (b : 1 ≤ B)
    (m : ∀ {v w : ℝ} {k : ℕ}, v ≤ w → S₀ v k → S₀ w k)
    (h : ∀ {v : ℝ} {k : ℕ}, S₀ v k → Shielded c k B) (g : Sparse c B S₀) (M : ℝ) :
    Via c M S₀ := by
  have U (t) (p : 0 < t) (q : t ≤ 1) : ∃ δ : ℝ, 0 < δ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, S₀ r k → GapAt c k t δ := by
    obtain ⟨A,l,r,e,H⟩ := g t p q
    obtain ⟨δ,y,F⟩ := fill s b p q l e
    exact ⟨δ,y,r,e,fun k V ↦ F (h V) (H k V)⟩
  choose f a H using U
  let Δ := fun t ↦ if j : 0 < t ∧ t ≤ 1 then f t j.1 j.2 else 1
  apply via (S₀:=S₀) (Γ:=Δ) s _ m _ M
  · intro t u v
    rw [show Δ t = _ from dite_eq_left (And.intro u v)]
    exact a t u v
  intro t u v
  rw [show Δ t = _ from dite_eq_left (And.intro u v)]
  exact H t u v

public theorem trial_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (g : Access c 1 S₀)
    (w : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, S₀ ε k ∧ Trial c B T R N ε k) : Ample c := by
  by_contra v
  obtain ⟨r,ε,θ,y,z,_,i,V⟩ := cluster_via s v b t le_rfl g N (lt_min p one_pos) (min_le_right _ _)
  let d := min r (min ε (θ/2))
  have a : d ≤ r := min_le_left _ _
  have h : d ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have D : d < θ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self i)
  have u : 0 < d := lt_min y (lt_min z (half_pos i))
  obtain ⟨k,A,H,Y,o,j,x,L,g₀,f,B₀,l₀,j₀,P⟩ := w d u
  have E : Moment.visits c k j x (min R 1) ⊆ Moment.visits c k j x R :=
    fun _ e ↦ mem_visits.mpr ⟨(mem_visits.mp e).1,(mem_visits.mp e).2.trans (min_le_left _ _)⟩
  obtain ⟨n,N,m,M,l,U,Z⟩ := V (H.trans_le a) Y (g.relax a A) L g₀ f
    ((Finset.card_le_card E).trans B₀) (l₀.trans h) (j₀.trans h)
  have C := P n (E N) m (E M) l
  have e := pos_of_mul_pos_right ((norm_pos_iff.mpr (sub_ne_zero.mpr Z)).trans_le C) u.le
  exact (mul_lt_mul_of_pos_right D e).not_ge (U.trans C)

public theorem sparse_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : VisitsSlow c B T R N Q)
    (g : Sparse c B (fun ε k ↦ Q k ∧ Trial c B T R N ε k)) : Ample c := by
  have m {v w : ℝ} {k : ℕ} (l : v ≤ w) (h : Q k ∧ Trial c B T R N v k) :
      Q k ∧ Trial c B T R N w k := ⟨h.1,h.2.relax l⟩
  have y := eventually_via (S₀:=fun ε k ↦ Q k ∧ Trial c B T R N ε k)
    s b m (fun h ↦ h.2.2.1) g 1
  apply trial_coverage s b t p y.access (N:=N)
  intro ε u
  obtain ⟨k,i,j⟩ := w ε u
  exact ⟨k,⟨i,j⟩,j⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
