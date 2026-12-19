module

public import MandelbrotArea.RimReturnPlaneDuoDetect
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
# A positive cost for cancellation against any other pair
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

variable {S₀ : ℝ → ℕ → Prop}

/-- The first two visits are isolated from the rest of their prefix.
All later visits are unrestricted. -/
public structure Pair (c : ℂ) (k i j : ℕ) (T σ ε : ℝ) : Prop where
  first : i < j
  last : j ≤ k
  separate : Single c k i j σ
  left : ‖Moment.point c k i‖ ≤ T
  right : ‖Moment.point c k j‖ ≤ T
  close : dist (Moment.point c k i) (Moment.point c k j) ≤ σ/2
  small : Moment.fraction c i j ≤ ε

public lemma Pair.relax (h : Pair c k i j T σ ε) (e : ε ≤ d) : Pair c k i j T σ d :=
  {h with small := h.small.trans e}

public theorem charge_gap (s : InfiniteReturns c) (v : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) (q : Access c 1 S₀) :
    ∃ r μ C K : ℝ, 0 < r ∧ 0 < μ ∧ 0 < C ∧ 0 ≤ K ∧
    ∀ {k i j n m : ℕ} {a : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → S₀ r k → Pair c k i j T σ (1/2) → n ≤ k → m ≤ k →
      Moment.fraction c n m ≤ 1/2 → changeAt c i j = a*changeAt c n m →
      μ ≤ C*(Real.sqrt (Moment.fraction c i j)+‖a‖*Real.sqrt (Moment.fraction c n m))+
        ‖a‖*(if n ≤ i ∧ m ≤ i then 0 else K) := by
  obtain ⟨A,y,W⟩ := FlightWindow.source b
  have U := one_pos.trans_le t
  have Y := one_pos.trans_le y
  obtain ⟨R,η,N,h,e,g,F⟩ := first_floor b t p
  obtain ⟨θ,z,D⟩ := floors b t p
  obtain ⟨M,w,H⟩ := Moment.circle b t (lt_min p h)
  have Z := one_pos.trans_le w
  obtain ⟨r,C,l,a₀,J⟩ := uniform_cost s v b w (q.mono le_rfl w)
  refine ⟨r,θ/(8*A*T^3),C,2*(N*(4096*A/η*(T+1)*M)),l,by positivity,a₀,by positivity,?_⟩
  intro k i j n m a u B₀ P L n₀ m₀ f V
  have Ω := W s B₀ (norm_nonneg _)
  have I := L.first.le.trans L.last
  obtain ⟨d,d₀,d₁,G⟩ := H s B₀ ((min_le_left _ _).trans L.separate.1) L.left
  obtain ⟨d₂,d₃⟩ := lt_min_iff.mp d₁
  have E := D s B₀ L.first L.last L.separate L.left L.right L.close
  obtain ⟨X,X₀⟩ := F s B₀ I L.left (fun n h ↦ L.separate.2 _ (h.trans L.first) h.ne)
  obtain ⟨G₀,Q,H₀⟩ := cross Ω L.first n₀ m₀ t w L.left L.separate g d₂ d₃ e X X₀
  refine (charge_lower Ω I E.2 t L.left L.right).trans
    (detect_pair s L.first L.separate d₀ d₂ (d₃.le.trans e) Q G H₀ ?_)
  exact fun _ z ↦ J u B₀ P I L.last n₀ m₀ L.small f V z

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
