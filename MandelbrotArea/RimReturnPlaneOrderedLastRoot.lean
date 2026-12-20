module

public import MandelbrotArea.RimReturnPlaneOrderedUniversal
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
# A last visit before landing at zero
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

/-- Every open set meeting the postcritical orbit contains a point
which lands exactly on zero. -/
public lemma root_inside (s : InfiniteReturns c) (j : ℕ)
    (a : IsOpen U) (m : critical j c ∈ U) :
    ∃ x ∈ U, ∃ n : ℕ, (quad c)^[n] x = 0 := by
  induction j generalizing U with
  | zero =>
    rw [critical_eq,iterate_zero_apply] at m
    obtain ⟨δ,p,A⟩ := Metric.isOpen_iff.mp a _ m
    obtain ⟨k,h⟩ := Recurrence.recurrent s (by positivity : 0 < Real.sqrt (δ/(2*10^121)))
    obtain ⟨x,n,_,v,d⟩ := early_hole s k
    have W := (Real.lt_sqrt (norm_nonneg _)).mp h
    exact ⟨x,A (mem_ball.mpr (d.trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp W))),n,v⟩
  | succ j ih =>
    have h : Continuous (quad c) := continuous_iff_continuousAt.mpr fun z ↦
      (quad_deriv c z).continuousAt
    rw [critical_eq,iterate_succ_apply',← critical_eq] at m
    obtain ⟨x,⟨e,r⟩,n,t⟩ := ih (a.preimage h |>.inter (isOpen_ne_fun continuous_id
      (continuous_const (y:=(0:ℂ))))) ⟨m,s.no_center _⟩
    cases n with
    | zero => exact (r t).elim
    | succ n => exact ⟨_,e,n,t⟩

/-- A final visit to an arbitrary open target meeting the postcritical
orbit. Only positive times before the next hit of zero count. -/
public lemma last_root (s : InfiniteReturns c) (a : IsOpen U) (m : critical j c ∈ U) :
    ∃ w ∈ U, ∀ q : ℕ, 0 < q → (quad c)^[q] w ∈ U →
      ∃ i < q, (quad c)^[i] w = 0 := by
  obtain ⟨x,e,n,t⟩ := root_inside s _ a m
  let I := (Finset.range (n+1)).filter fun i ↦ (quad c)^[i] x ∈ U
  have E : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),e⟩⟩
  let l := I.max' E
  obtain ⟨b,d⟩ := Finset.mem_filter.mp (Finset.max'_mem I E)
  have X : l < n+1 := Finset.mem_range.mp b
  refine ⟨(quad c)^[l] x,d,?_⟩
  intro q p g
  rw [← iterate_add_apply] at g
  have W : n < q+l := by
    by_contra! h
    have Y : q+l ≤ l := I.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),g⟩)
    omega
  exact ⟨n-l,by omega,by rw [← iterate_add_apply,Nat.sub_add_cancel (by omega),t]⟩

public theorem last_future (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ failures (L:Filter ι) c κ₀) (p : 0 < d) :
    ∀ᶠ i in (L:Filter ι), let u := critical (κ₀ i) c
      ∃ w ∈ ball (u*o) (1024*(2*(‖u‖*d))),
        ∀ q : ℕ, 0 < q → ¬future c (u*o) w (2*(‖u‖*d)) q := by
  obtain ⟨α,_,f⟩ := nearby L s b t e h g p
  filter_upwards [f (0+1)] with i G
  obtain ⟨j,m,_⟩ := (G o (mem_ball_self (half_pos p))).actual_count s (s.no_center _)
  have a := mul_pos (norm_pos_iff.mpr (s.no_center (κ₀ i))) p
  obtain ⟨w,u,F⟩ := last_root s (j:=j) (isOpen_ball (x:=critical (κ₀ i) c*o)
    (ε:=1024*(2*(‖critical (κ₀ i) c‖*d)))) (mem_ball.mpr (by linarith only [a,mem_closedBall.mp m]))
  refine ⟨w,u,?_⟩
  intro q v K
  obtain ⟨l,r,A⟩ := F q v K.1
  exact K.2 l r A

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
