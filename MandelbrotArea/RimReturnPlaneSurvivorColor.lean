module

public import MandelbrotArea.RimReturnPlaneSurvivorMatches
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
# Separate inverse packing on the color classes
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

public lemma Encounter.mem (h : Encounter c y z n R i g v) :
    i ∈ times c y n R :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.time,h.post⟩

public lemma Encounter.apart (h : Encounter c y z n R i g v)
    (b : Encounter c y z n R j f w) (e : i ≠ j)
    (u : ¬matched c y z n R (i-j+(j-i))) :
    f 0 ∉ g '' Renorm.disk := by
  obtain ⟨_,H⟩ := h.branch
  obtain ⟨_,J⟩ := b.branch
  intro q
  apply u
  have Y := H.inside q
  rcases e.lt_or_gt with t|t
  · left
    have L := b.time
    rw [show n-(i-j+(j-i))=i+(n-j) by omega,iterate_add_apply,← b.orbit]
    exact Y
  right
  rw [show i=i-j+(j-i)+j by omega,iterate_add_apply,J.center] at Y
  exact Y

/-- Each color has a separate packing bound on the same observation disk. -/
public theorem total.painted (h : total c y z n R m B) (s : Segment c y z k n A R)
    (q : sparse (matched c y z n R) (times c y n R) N)
    (p : 0 < ε) (b : ε ≤ 1/4)
    (w : ∀ l < n, (stretch (1-ε^2)+1)*‖critical k c‖^2 ≤ A*‖(quad c)^[l] z‖^2) :
    B ≤ ((N:ℝ)+1)*(10^23*ε) := by
  obtain ⟨I,G,V,t,rfl⟩ := h
  obtain ⟨F,H⟩ := q.paint
  have L (a : Fin (N+1)) :
      ∑ i ∈ I with F i = a, Univalent.Punctured.loss (V i) ≤ 10^23*ε := by
    let J := I.filter fun i ↦ F i = a
    have e (i) (u : i ∈ J) := (t i (Finset.mem_filter.mp u).1).2
    have y₀ : Univalent.Punctured.Family J c G V := by
      refine ⟨fun i u ↦ ?_,fun i u ↦ mem_ball_zero_iff.mp (e i u).inside,
        fun i u ↦ ?_,fun i u ↦ (e i u).hits,?_⟩
      · obtain ⟨_,j⟩ := (e i u).branch
        exact j.source
      · intro d
        have r := (e i u).rim
        rw [d,norm_zero] at r
        norm_num at r
      intro i u j l d
      exact (e i u).apart (e j l) d (H i (e i u).mem j (e j l).mem d
        ((Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp l).2.symm))
    exact y₀.sum p.le b (fun i u ↦ s.thin (e i u) p w)
  rw [← Finset.sum_fiberwise I F (fun i ↦ Univalent.Punctured.loss (V i))]
  apply (Finset.sum_le_sum (fun i _ ↦ L i)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,le_refl]

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
