module

public import MandelbrotArea.RimReturnPlaneConcentrationLocal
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
# A concentrated velocity forces isolation regardless of the signed sums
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

namespace Concentration
open Coupling

/-- A bounded local count excludes any repetition around the center
of the count up to the last counted time. -/
public lemma distinct (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (N : ℕ) (p : 0 < R) (o : R ≤ 1)
    (v : 0 < θ) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k i j l n : ℕ} {K M : ℝ}, Shielded c k B →
      Control c k K θ → Spike c k l M K ε → j ≤ n → n ≤ k →
      ‖Moment.point c k j‖ ≤ T → (Moment.visits c k n (Moment.point c k j) R).card ≤ N →
      i ≤ n → i ≠ j → δ < dist (Moment.point c k i) (Moment.point c k j) := by
  obtain ⟨d,y,H⟩ := sparse s f b t N p o v e
  refine ⟨d,y,?_⟩
  intro k i j l n K M U D Q J W L G I A
  have Y (m : ℕ) (z : m ≤ n) : (Moment.visits c k m (Moment.point c k j) R).card ≤ N := by
    apply le_trans _ G
    apply Finset.card_le_card
    intro m u
    obtain ⟨a,g⟩ := mem_visits.mp u
    exact mem_visits.mpr ⟨a.trans z,g⟩
  have X : dist (Moment.point c k j) (Moment.point c k j) ≤ d := by simpa using y.le
  by_contra! P
  rcases lt_or_gt_of_ne A with h|h
  · exact (Y j J).not_gt (H U D Q ⟨h,J.trans W,L,P,X⟩)
  exact (Y i I).not_gt (H U D Q ⟨h,I.trans W,L,X,P⟩)

/-- No control of the individual signed derivative sums is needed. -/
public theorem isolated (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (v : 0 < θ) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k l : ℕ} {K : ℝ}, Shielded c k B →
      Control c k K θ → Spike c k l T K ε →
      (∀ i ≤ k, i ≠ l → δ*‖critical k c‖ < dist (critical i c) (critical l c)) ∧
      (∀ n ≤ l, Backward.Inverse c (critical l c) (critical (l-n) c) n
        (δ*‖critical k c‖)) := by
  obtain ⟨R,N,p,o,F⟩ := peak_count s f b t v e
  obtain ⟨d,y,G⟩ := distinct s f b t N p o v e
  refine ⟨d,y,?_⟩
  intro k l K U D Q
  have q := norm_pos_iff.mpr (s.no_center k)
  have X (i : ℕ) (I : i ≤ k) (z : i ≠ l) : d*‖critical k c‖ <
      dist (critical i c) (critical l c) := by
    have H := G U D Q Q.time le_rfl Q.position (F U D Q) I z
    rwa [Moment.point,Moment.point,scale_dist,lt_div_iff₀ q] at H
  exact ⟨X,fun n ↦ branches (mul_pos y q)
    (fun i h ↦ (X i (h.le.trans Q.time) h.ne).le)⟩
end Concentration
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
