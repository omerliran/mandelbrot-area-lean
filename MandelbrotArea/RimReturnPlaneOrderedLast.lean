module

public import MandelbrotArea.RimReturnPlaneOrderedShorten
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
# The last prescribed number of visits share a common inverse radius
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

/-- Choose a terminal segment in the order on visit times. -/
public lemma last_visits {J : Finset ℕ} (t : N ≤ J.card) :
    ∃ I ⊆ J, I.card = N ∧ ∀ i ∈ I, ∀ j ∈ J, i < j → j ∈ I := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases t.eq_or_lt with e|d
    · exact ⟨J,Subset.rfl,e.symm,fun _ _ _ w _ ↦ w⟩
    have v := Finset.card_pos.mp (Nat.zero_le N |>.trans_lt d)
    let i := J.min' v
    have m : i ∈ J := J.min'_mem v
    have u : N ≤ (J.erase i).card := by rw [Finset.card_erase_of_mem m];omega
    obtain ⟨I,f,k,l⟩ := ih _ (Finset.erase_ssubset m) u
    refine ⟨I,f.trans (Finset.erase_subset i J),k,?_⟩
    intro x g y p q
    have b : i ≤ x := J.min'_le x (Finset.mem_erase.mp (f g)).2
    exact l x g y (Finset.mem_erase.mpr ⟨by omega,p⟩) q

public lemma suffix_card {I : Finset ℕ} (p : i < n)
    (h : ∀ j ∈ prior c y z n R, i < j → j ∈ I) :
    (prior c y ((quad c)^[i] z) (n-i) R).card ≤ I.card := by
  refine Finset.card_le_card_of_injOn (fun j ↦ j+i) ?_ (fun _ _ _ _ e ↦ Nat.add_right_cancel e)
  intro j m
  obtain ⟨u,w,v⟩ := Finset.mem_filter.mp m
  have q := Finset.mem_range.mp u
  refine h (j+i) ?_ (by omega)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,by rwa [iterate_add_apply]⟩

public lemma suffix_avoid (p : i < n)
    (h : Continuation.Avoid c u z n α) :
    Continuation.Avoid c u ((quad c)^[i] z) (n-i) α := by
  intro j m
  rw [← iterate_add_apply]
  exact h (j+i) (by omega)

/-- Many earlier visits to the same disk on a single orbit. Each
remaining segment has a large inverse and small forward derivative. -/
@[expose] public def trail (c z y : ℂ) (n : ℕ) (R : ℝ) (N : ℕ) :=
  ∃ I ⊆ prior c y z n R, I.card = N ∧ ∀ i ∈ I,
    ‖deriv ((quad c)^[n-i]) ((quad c)^[i] z)‖ < 4 ∧
    ∃ g, Lift c g y (n-i) (250*R) ∧ g y = (quad c)^[i] z

public lemma select_visits (s : InfiniteReturns c)
    (h : Works c k o r α N) (v : 0 < n)
    (m : (quad c)^[n] z = y)
    (t : y ∈ closedBall (critical k c*o) (‖critical k c‖*r))
    (w : Continuation.Avoid c (critical k c) z n α)
    (p : 0 < r) (l : blocked c z y n (‖critical k c‖*r)) :
    let R := ‖critical k c‖*r
    trail c z y n R N ∨
      ∃ i ∈ prior c y z n R, blocked c z ((quad c)^[i] z) i (R/2) := by
  let R := ‖critical k c‖*r
  have V := mul_pos (norm_pos_iff.mpr (s.no_center k)) p
  have a : N < (prior c y z n R).card := by
    by_contra! g
    obtain ⟨G,d,e⟩ := h.lift v m t w g
    exact l ⟨G,Continuation.recenter d V (by rw [dist_self];linarith only [V]),e⟩
  obtain ⟨I,H,K,L⟩ := last_visits a.le
  by_cases A : ∃ i ∈ prior c y z n R, blocked c z ((quad c)^[i] z) i (R/2)
  · exact Or.inr A
  refine Or.inl ⟨I,H,K,?_⟩
  intro i e
  have j := Finset.mem_range.mp (Finset.mem_filter.mp (H e)).1
  have Z := (suffix_card j (L i e)).trans K.le
  obtain ⟨g,g₁,g₂⟩ := h.lift (z:=(quad c)^[i] z) (n:=n-i) (by omega)
    (by rw [← iterate_add_apply,Nat.sub_add_cancel j.le,m]) t (suffix_avoid j w) Z
  refine ⟨lt_of_not_ge ?_,g,g₁,g₂⟩
  exact fun D ↦ A ⟨i,H e,shorten V l j g₁ D g₂⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
