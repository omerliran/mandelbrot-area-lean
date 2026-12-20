module

public import MandelbrotArea.RimReturnPlaneMotionExtra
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
# Arbitrarily close preimages across compact subdisks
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

open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- The entire compact parameter disk can use one precritical
graph of fixed lag depth. -/
public theorem deep_zeros (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in (L:Filter ι),
      ∃ Z : ℂ → ℂ, ∀ a ∈ closedBall c (α*proximity c (κ₀ v)),
        (quad a)^[m*(J₁ v-I₀ v)] (Z a) = 0 ∧
        dist (Z a / critical (I₀ v) a) 1 ≤ ε := by
  obtain ⟨β₁,x,y⟩ := exists_between q
  obtain ⟨d,d₀,H⟩ := keep_close_core (2*α/(β₁-α)) u
  obtain ⟨A,S,F⟩ := FlightWindow.source b₀
  have P := one_pos.trans_le S
  obtain ⟨m,K,a,_,G⟩ := tame_all L s b₀ t e w (div_pos d₀ P)
  refine ⟨m,a,?_⟩
  filter_upwards [w _ one_pos,G,clear_extra L s f b₀ t e w (p.trans x) y m] with v g j B₁
  obtain ⟨z,h,k,_⟩ := j
  have r := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have w₁ := slice_core s (κ₀ v) x
  have V := g.2.first.le.trans g.2.last
  have Ω := F s g.1 (norm_nonneg _)
  have O := Ω.earlier _ V
  rw [Ω.final] at O
  have T₀ : dist z (critical (I₀ v) c) ≤ d*‖critical (I₀ v) c‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ P] at k
    apply le_of_mul_le_mul_right _ P
    linarith only [k,mul_le_mul_of_nonneg_left O d₀.le]
  have Q := Nat.mul_pos a (Nat.sub_pos_of_lt g.2.first)
  obtain ⟨Z,U,D⟩ := Punctures.extend B₁ (mem_ball_self (mul_pos (p.trans x) r))
    (Nat.le_succ_of_le (Nat.le_add_left _ (κ₀ v))) h
  rw [← D] at T₀
  have R := H w₁ (mul_pos p r).le Q U (fun b l ↦ B₁ b l _ (by omega))
    (i:=I₀ v) (by
      intro b l i
      apply B₁ b l (I₀ v+m*(J₁ v-I₀ v)) (by omega)
      rw [← critical_split,i,U.ends b l]) T₀
  exact ⟨Z,fun b l ↦ ⟨U.ends b (w₁.inside l),R b l⟩⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
