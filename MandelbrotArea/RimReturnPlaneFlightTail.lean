module

public import MandelbrotArea.RimReturnPlaneFlightOffset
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
# A sparse set of late posts suffices for gaps over the whole orbit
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
open Rescaling.Span WideFlat
variable {Ψ : ℝ → ℝ}

/-- A post is tested only after the orbit of a point in a prescribed
small open disk about the critical value has reached zero. -/
@[expose] public def After (c : ℂ) (k : ℕ) (A : ℝ) (i : ℕ) :=
  ∃ j, k < j ∧ j ≤ i ∧ ∃ z, (quad c)^[j] z = 0 ∧ A*dist z c < ‖critical k c‖^2

public lemma split_time (h : Shielded c k B) (b : B ≤ A) (i : ℕ) :
    WideFlat.Shield c i ‖critical k c‖ A ∨ After c k A i := by
  by_cases e : WideFlat.Shield c i ‖critical k c‖ A
  · exact Or.inl e
  unfold WideFlat.Shield at e
  push Not at e
  obtain ⟨z,⟨j,l,g⟩,v⟩ := e
  exact Or.inr ⟨j,lt_of_not_ge (fun y ↦ v.not_ge (protects h b z ⟨j,y,g⟩)),l,z,g,v⟩

@[expose] public def TailAt (c : ℂ) (k : ℕ) (t A ε : ℝ) :=
  ∀ x : ℂ, ∀ r : ℝ, 0 ≤ r → ‖x‖+r ≤ 1/t →
    ∃ a ∈ Icc r (r+t), ∀ i : ℕ, After c k A i →
      ε ≤ |dist (critical i c / critical k c) x - a|

@[expose] public def TailGaps (c : ℂ) (k : ℕ) (Ψ Γ : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → TailAt c k t (Ψ t) (Γ t)

public lemma subinterval {a₀ : ℝ} (g : 0 < ε) (h : d ≤ t/2) (y : d ≤ ε/2) (p : 0 < d)
    (z : a₀ ∈ Icc r (r+t)) :
    ∃ w : ℝ, r ≤ w ∧ w+d ≤ r+t ∧ ∀ a ∈ Icc w (w+d), |a-a₀| ≤ ε/2 := by
  by_cases m : a₀+d ≤ r+t
  · refine ⟨a₀,z.1,m,?_⟩
    rintro a ⟨i,j⟩
    rw [abs_le]
    constructor <;> linarith only [g,y,i,j]
  refine ⟨a₀-d,by linarith only [m,h],by linarith only [z.2],?_⟩
  rintro a ⟨i,j⟩
  rw [abs_le]
  constructor <;> linarith only [p,y,i,j]

public lemma fill (s : InfiniteReturns c) (b : 1 ≤ B)
    (w : 0 < t) (q : t ≤ 1) (h : B ≤ A) (g : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ}, Shielded c k B → TailAt c k t A ε →
    ∀ x : ℂ, ∀ r : ℝ, 0 ≤ r → ‖x‖+r ≤ 1/t →
      ∃ a ∈ Icc r (r+t), ∀ i : ℕ, δ ≤ |dist (critical i c / critical k c) x - a| := by
  let d := min (t/2) (ε/2)
  have p := lt_min (half_pos w) (half_pos g)
  have l : d ≤ t/2 := min_le_left _ _
  have j : d ≤ ε/2 := min_le_right _ _
  obtain ⟨θ,v,F⟩ := offset (b.trans h) (show 1 ≤ 1/t+1 by have := div_pos one_pos w; linarith)
    p (by change d ≤ 1; linarith only [q,l])
  refine ⟨min θ (ε/2),lt_min v (half_pos g),?_⟩
  intro k H G x r u a
  obtain ⟨b₀,y,U⟩ := G x r u a
  obtain ⟨m,M,N,D⟩ := subinterval g l j p y
  obtain ⟨a₀,z,J⟩ := F s (fun i g x e ↦ (H i g x e).trans
    (mul_le_mul_of_nonneg_right h dist_nonneg)) x m (by linarith only [N,p,a,q])
  refine ⟨a₀,⟨M.trans z.1,z.2.trans N⟩,?_⟩
  intro i
  rcases split_time H h i with V|V
  · exact (min_le_left _ _).trans (J i V)
  apply (min_le_right _ _).trans
  linarith only [abs_sub_le (dist (critical i c / critical k c) x) a₀ b₀,D a₀ z,U i V]

public theorem complete (s : InfiniteReturns c) (b : 1 ≤ B)
    (p : ∀ t, 0 < t → t ≤ 1 → B ≤ Ψ t) (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ Δ : ℝ → ℝ, (∀ t, 0 < t → t ≤ 1 → 0 < Δ t) ∧
      ∀ {k : ℕ}, Shielded c k B → TailGaps c k Ψ Γ → Gaps c k Δ := by
  choose f a H using fun t i j ↦ fill s b i j (p t i j) (g t i j)
  let Δ := fun t ↦ if j : 0 < t ∧ t ≤ 1 then f t j.1 j.2 else 1
  refine ⟨Δ,?_,?_⟩
  · intro t u v
    rw [show Δ t = _ from dite_eq_left (And.intro u v)]
    exact a t u v
  intro k W e t i j
  rw [show Δ t = _ from dite_eq_left (And.intro i j)]
  exact H t i j W (e t i j)

public theorem tail_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : ∀ t, 0 < t → t ≤ 1 → B ≤ Ψ t) (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) (v : 0 < R)
    (w : VisitsSlow c B T R N (fun k ↦ TailGaps c k Ψ Γ)) : Ample c := by
  obtain ⟨Δ,h,F⟩ := complete s b p g
  exact post_coverage s b t h v w (fun _ ↦ F)

public theorem tail_inside {u : ℕ} (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : ∀ t, 0 < t → t ≤ 1 → B ≤ Ψ t) (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (e : 0 < η) (v : 0 < R) (w : Inside c B T R η u (fun k ↦ TailGaps c k Ψ Γ)) :
    Ample c := by
  obtain ⟨Δ,h,F⟩ := complete s b p g
  exact inside_coverage s b t e v w h (fun _ ↦ F)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
