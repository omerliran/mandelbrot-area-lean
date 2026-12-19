module

public import MandelbrotArea.RimReturnPlaneFlightDelay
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
# Uniform separation for all inverse data up to a shielded time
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
@[expose] public def Close (G H : ℂ → ℂ) (ε : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ 1/2 → dist (G z) (H z) < ε

public lemma Close.symm (h : Close G H ε) : Close H G ε :=
  fun z u ↦ by rw [dist_comm]; exact h _ u

public lemma Close.trans (h : Close G H ε) (w : Close H F δ) : Close G F (ε+δ) :=
  fun _ u ↦ (dist_triangle _ _ _).trans_lt (add_lt_add (h _ u) (w _ u))

public lemma Close.increase (h : Close G H ε) (d : ε ≤ δ) : Close G H δ :=
  fun _ u ↦ (h _ u).trans_le d

public theorem separate (s : InfiniteReturns c) (i : 0 < K)
    (p : 0 < d) (w : d ≤ ‖o‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k m n : ℕ} {G H : ℂ → ℂ}, Shielded c k B →
      n ≤ m+k → m ≤ n+k → Family G K → Family H K →
      Branch c (critical k c) o d n G → Branch c (critical k c) o d m H →
      Close G H ε → n = m ∧ EqOn G H (closedBall 0 (1/2)) := by
  have j := p.trans_le w
  let M := max 1 (‖o‖^2*B)
  obtain ⟨a,t,h⟩ := WideFlat.no_return (show 1 ≤ M from le_max_left _ _)
    (div_pos p j) ((div_le_one j).mpr w)
  let η := min a (1/2)
  have q : 0 < η := by unfold η; positivity
  have y : η ≤ 1/2 := min_le_right _ _
  refine ⟨η/(64*K),by positivity,?_⟩
  intro k m n G H W N J g g' T T' V
  have u := s.no_center k
  have A : WideFlat.Shield c k ‖critical k c*o‖ M := by
    intro z Z
    obtain ⟨r,d₀,D⟩ := Z
    rw [norm_mul,mul_pow,mul_comm]
    exact (mul_le_mul_of_nonneg_left (W r d₀ z D) (sq_nonneg ‖o‖)).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have U := h s (by rw [norm_mul]; exact mul_pos (norm_pos_iff.mpr u) j) A
  have e {l : ℕ} (l₀ : 0 < l) (v : l ≤ k)
      (f : WideFlat.DiskAt c (critical k c*o) l (d/‖o‖*‖critical k c*o‖) η) : False :=
    U ⟨l,l₀,Nat.lt_succ_of_le v,fun z m ↦ (f z m).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))⟩
  rcases lt_trichotomy n m with l|rfl|l
  · exact (e (l:=m-n) (by omega) (by omega) (flat u p w g' l.le T' T q y V)).elim
  · exact ⟨rfl,coincidence u p g T T' q y V.symm⟩
  exact (e (l:=n-m) (by omega) (by omega) (flat u p w g l.le T T' q y V.symm)).elim

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
