module

public import MandelbrotArea.RimReturnPlaneMotionMean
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
# Control at a first exit over the annulus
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
public theorem iterate_price (h : AnalyticOnNhd ℂ f univ) (p : 0 < K)
    (b : ∀ z : ℂ, ‖z‖ < R → ‖deriv f z‖ ≤ K)
    (u : ∀ i < n, ‖f^[i] x‖ < R) : ‖deriv (f^[n]) x‖ ≤ K^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have A := ih fun i t ↦ u i (by omega)
    have D : Differentiable ℂ f := fun z ↦ (h z (mem_univ _)).differentiableAt
    rw [iterate_succ',deriv_comp x (D _) (D.iterate n _),norm_mul,pow_succ']
    exact mul_le_mul (b _ (u n (by omega))) A (norm_nonneg _) p.le

/-- Stop at the first time any point of the starting disk reaches
the outer circle. Before this time the entire disk stays inside it. -/
public theorem first_large (h : AnalyticOnNhd ℂ f univ) (p : 1 ≤ K) (q : r < R)
    (b : ∀ z : ℂ, ‖z‖ < R → ‖deriv f z‖ ≤ K)
    (w : ∀ i ≤ n, ‖f^[i] 0‖ ≤ r)
    (o : ∃ i ≤ n, ∃ x : ℂ, ‖x‖ < d ∧ R ≤ ‖f^[i] x‖)
    (a : d ≤ R) (t : 0 < T) (e : T*d ≤ R-r) :
    ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ ∃ x : ℂ, ‖x‖ < d ∧ ‖f^[i] x‖ ∈ Icc r R ∧
      T < ‖deriv (f^[i]) x‖ ∧ ‖deriv (f^[i]) x‖ ≤ K^n := by
  let m := Nat.find o
  obtain ⟨l,y,u,v⟩ := Nat.find_spec o
  have j : 0 < m := by
    by_contra! g
    change R ≤ ‖f^[m] y‖ at v
    rw [Nat.eq_zero_of_le_zero g,iterate_zero_apply] at v
    exact (u.trans_le a).not_ge v
  have A : AnalyticOnNhd ℂ (f^[m]) univ := by
    have D : Differentiable ℂ f := fun z ↦ (h z (mem_univ _)).differentiableAt
    exact fun z _ ↦ (D.iterate m).analyticAt z
  obtain ⟨z,l₁,s₁,L⟩ := cross_large A (w m l) q v t
    ((mul_lt_mul_of_pos_left u t).trans_le e)
  refine ⟨m,j,l,z,l₁.trans_lt u,s₁,L,?_⟩
  apply le_trans _ (pow_le_pow_right₀ p l)
  apply iterate_price h (one_pos.trans_le p) b
  intro i g
  by_contra! Q
  exact Nat.find_min o g ⟨g.le.trans l,z,l₁.trans_lt u,Q⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
