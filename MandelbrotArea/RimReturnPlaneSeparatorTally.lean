module

public import MandelbrotArea.RimReturnPlaneSeparatorScaleCount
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
# A sublinear count up to the exponential band index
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

namespace Scale

@[expose] public def tally (c : ℂ) (B L A δ : ℝ) (n : ℕ) : ℕ :=
  (indices c B L A δ 0 (2^n)).card

public lemma tally_le : tally c B L A δ n ≤ 2^n+1 := by
  have V := Finset.card_filter_le (Finset.Icc 0 (2^n : ℕ)) (bad c B L A δ)
  rwa [Nat.card_Icc,Nat.sub_zero] at V

public lemma tally_step (n m : ℕ) :
    tally c B L A δ (n+m) ≤ tally c B L A δ n +
      (indices c B L A δ (2^n) (2^n*2^m)).card := by
  have U : indices c B L A δ 0 (2^(n+m)) ⊆
      indices c B L A δ 0 (2^n) ∪ indices c B L A δ (2^n) (2^n*2^m) := by
    intro i I
    obtain ⟨⟨_,W⟩,X⟩ := member.mp I
    rw [pow_add] at W
    rw [Finset.mem_union,member,member]
    rcases le_total i (2^n) with a|a
    · exact Or.inl ⟨⟨Nat.zero_le _,a⟩,X⟩
    · exact Or.inr ⟨⟨a,W⟩,X⟩
  exact (Finset.card_le_card U).trans (Finset.card_union_le ..)

public lemma slow_tally (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d₀ : 0 < δ) (l : 1 < L) (A : ℝ)
    (D : ℕ) (d : 0 < D) :
    ∃ M : ℕ, ∀ n : ℕ, D*tally c B L A δ n ≤ n+M := by
  obtain ⟨g,p,G⟩ := bounded_count s f b d₀
  let m := D*g
  have o := Nat.mul_pos d p
  obtain ⟨a,V⟩ := eventually_atTop.mp (G l A (2^m) (by positivity))
  refine ⟨D*(2^(a+m)+1),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ a+m
    · have U := (tally_le (c:=c) (B:=B) (L:=L) (A:=A) (δ:=δ)).trans (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide : 0 < 2) h) 1)
      exact (Nat.mul_le_mul_left D U).trans (Nat.le_add_left ..)
    let j := n-m
    have Y : j+m = n := Nat.sub_add_cancel (by omega)
    have Z := ih j (by unfold j m;omega)
    have W := V (2^j) (le_trans (show a ≤ j by omega) (Nat.lt_two_pow_self).le)
    have X := (tally_step (c:=c) (B:=B) (L:=L) (A:=A) (δ:=δ) j m).trans
      (Nat.add_le_add_left W _)
    rw [Y] at X
    have R := Nat.mul_le_mul_left D X
    rw [Nat.mul_add] at R
    change D*tally c B L A δ n ≤ D*tally c B L A δ j + m at R
    omega

end Scale


end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
