module

public import MandelbrotArea.RimReturnPlaneExchangeReverse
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
# Counting the branches of an induced map on a test domain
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
/-- V is a disk of targets and U is the possibly larger return domain. -/
public structure Trip (c : ℂ) (U V : Set ℂ) (k : ℕ) (g : ℂ → ℂ) : Prop where
  pos : 0 < k
  inside : V ⊆ U
  connected : IsPreconnected V
  opened : IsOpen V
  ana : AnalyticOnNhd ℂ g V
  inv : ∀ z ∈ V, (quad c)^[k] (g z) = z
  start : MapsTo g V U
  misses : ∀ z ∈ V, ∀ i, 0 < i → i < k → (quad c)^[i] (g z) ∉ U

namespace Trip
variable (h₁ : Trip c U V k g)
include h₁

public lemma inj : InjOn g V := by
  intro z p w q j
  exact (h₁.inv z p).symm.trans ((congrArg ((quad c)^[k]) j).trans (h₁.inv w q))

public lemma image_open (m : IsOpen E) (a : E ⊆ V) : IsOpen (g '' E) := by
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨z,b,rfl⟩
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp m z b
  have t := norm_pos_iff.mpr (h₁.inj.deriv_ne_zero h₁.opened (a b) (h₁.ana _ (a b)))
  exact ⟨r*‖deriv g z‖/4,by positivity,(koebe_quarter' (h₁.ana.mono (s.trans a))
    (h₁.inj.mono (s.trans a))).trans (image_mono s)⟩

public lemma source_sub (a : E ⊆ V) : g '' E ⊆ source c U E := by
  rintro _ ⟨z,m,rfl⟩
  exact byTime h₁.pos (h₁.start (a m)) (by rw [h₁.inv _ (a m)]; exact m)
    (h₁.misses z (a m))

public theorem agree (h₂ : Trip c U V n f) (a : z ∈ g '' V) (b : z ∈ f '' V) :
    EqOn g f V := by
  obtain ⟨x,u,rfl⟩ := a
  obtain ⟨y,v,w⟩ := b
  have hk : n = k := by
    rcases lt_trichotomy n k with d|e|d
    · apply False.elim
      apply h₁.misses x u n h₂.pos d
      rw [← w,h₂.inv y v]
      exact h₂.inside v
    · exact e
    apply False.elim
    apply h₂.misses y v k h₁.pos d
    rw [w,h₁.inv x u]
    exact h₁.inside u
  subst n
  refine h₁.ana.eqOn_of_preconnected_of_eventuallyEq h₂.ana h₁.connected u ?_
  have q : g x ∈ f '' V := ⟨_,v,w⟩
  filter_upwards [h₁.opened.mem_nhds u,(h₁.ana x u).continuousAt.eventually
    ((h₂.image_open h₁.opened Subset.rfl).mem_nhds q)] with w i t
  obtain ⟨u',l,e⟩ := t
  have j := congrArg ((quad c)^[k]) e
  rw [h₁.inv _ i,h₂.inv _ l] at j
  exact e.symm.trans (congrArg f j)

end Trip

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
