module

public import MandelbrotArea.RimReturnPlaneFlightRange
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
# Compactness and separation of limiting inverse branches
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
variable {eligible : ℂ → ℝ → ℕ → Prop} {allowed : ℕ → ℕ → Prop}

public lemma family_limit (L : Ultrafilter ι) (h : ∀ i, Family (Y i) K) :
    ∃ G, Family G K ∧
      (∀ z, ‖z‖ < 1 → Regular (L:Filter ι) Y G z) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι), Close G (Y i) ε := by
  obtain ⟨G,a,e⟩ := Family.compact L h
  have U := Family.uniform h (l:=(L:Filter ι)) (G:=G)
    (fun z p ↦ (e z p).1.comp tendsto_id tendsto_const_nhds)
  have V : TendstoUniformlyOn Y G (L:Filter ι) (closedBall 0 (1/2)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).mp (U.mono (closedBall_subset_ball (by norm_num)))
  refine ⟨G,a,fun z p ↦ (e z p).1,?_⟩
  intro ε p
  exact (Metric.tendstoUniformlyOn_iff.mp V ε p).mono
    fun _ g z m ↦ g _ (mem_closedBall_zero_iff.mpr m)

/-- Branches are restricted to the unit disk only in the target coordinate. -/
@[expose] public def Seen (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (allowed : ℕ → ℕ → Prop) (o : ℂ) (d K : ℝ)
    (G : ℂ → ℂ) :=
  Family G K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ n : ℕ, 0 < n ∧ allowed (κ₀ i) n ∧
    ∃ H : ℂ → ℂ, Family H K ∧ Branch c (critical (κ₀ i) c) o d n H ∧ Close G H ε

public lemma target_family (e : 1 ≤ K*d) (a : ‖o‖ ≤ K) (b : d ≤ K) (p : 0 < d) :
    Family (Target o d) K := by
  have v : ‖deriv (Target o d) 0‖ = d := by
    have E : HasDerivAt (Target o d) ((d:ℂ)*1) 0 :=
      ((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).const_add o
    rw [E.deriv,mul_one,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact ⟨(target_analytic _ _).mono (subset_univ _),(target_inj _ p).injOn,
    by rwa [target_base],by rwa [v],by rwa [v]⟩

public theorem no_identity [l.NeBot] (s : Separated c eligible allowed)
    (h : ∀ᶠ i in l, eligible o d (κ₀ i)) (p : 0 < d) (w : d ≤ ‖o‖)
    (a : ‖o‖ ≤ K) (e : 1 ≤ K*d) (g : Seen l c κ₀ allowed o d K G) :
    ¬EqOn G (Target o d) (ball 0 1) := by
  intro E
  obtain ⟨ε,f,S⟩ := s.apart g.1.pos p w
  obtain ⟨i,W,n,j,q,H,U,T,Y⟩ := (h.and (g.2 ε f)).exists
  have y : Close (Target o d) H ε := fun z t ↦ by
    rw [← E (mem_ball_zero_iff.mpr (by linarith only [t] : ‖z‖ < 1))]
    exact Y _ t
  have r := S (n:=0) W (s.zero _) q
    (target_family e a (w.trans a) p) U (fun _ _ ↦ rfl) T y
  exact j.ne r.1

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
