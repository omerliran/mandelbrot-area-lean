module

public import MandelbrotArea.RimReturnPlaneSeparatorBackward
public import MandelbrotArea.RescaleRetreatCutoff
public import MandelbrotArea.RimReturnGapSubperiodExponential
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
# Center distances over every logarithmic backward interval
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

/-- On a fixed relative drop ending at k there is a strong visit
shorter than any prescribed fraction of the elapsed time. -/
public theorem short_drop (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (N : ℕ) :
    ∃ T θ : ℝ, 1 ≤ T ∧ 0 < θ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n,
        (1+δ)*proximity c k ≤ proximity c n →
          ∃ m, (N+1)*(m+1) < k-n ∧ ‖critical m c‖ ≤ T*‖critical k c‖ ∧
            θ ≤ ‖dyn c (m+1)‖ ∧ θ ≤ 2*T*‖critical k c‖*‖dyn c m‖ := by
  obtain ⟨T,θ,t,p,H⟩ := backward s f b N
  refine ⟨T,θ,t,p,?_⟩
  intro δ d
  filter_upwards [H δ d] with k G h n g
  obtain ⟨m,u,a,_,y⟩ := G h
  have l : n < k-(N+1)*(m+1) :=
    lt_of_not_ge (fun e ↦ y.not_ge (g.trans (proximity_mono c e)))
  refine ⟨m,by omega,u,a,?_⟩
  rw [Rescaling.critical_step] at a
  linarith only [a,mul_le_mul_of_nonneg_right u (norm_nonneg (dyn c m))]

/-- The elementary estimate used for both a shorter window and
the whole period. -/
public lemma short_scale (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 < L) (A : ℝ) (p : 4 < L^j) (u : 1 ≤ T) (v : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ N m : ℕ, 2*j*m ≤ N →
      θ ≤ 2*T*‖critical k c‖*‖dyn c m‖ → L^N*‖critical k c‖ ≤ A → False := by
  have r := one_pos.trans_le u
  let R := θ^2/(8*T^2*(|A|+1))
  have q : 0 < R := by unfold R; positivity
  filter_upwards [Span.Retreat.shrinking s b q] with k H h N m l o z
  have x : j*(m*2) ≤ N := by rwa [show j*(m*2) = 2*j*m by ring]
  have D : ‖dyn c m‖^2 ≤ L^N := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (Dirichlet.estimates s.exceptional_mem.1 m).1 2)
    apply le_trans _ (pow_le_pow_right₀ t.le x)
    rw [pow_mul,← pow_mul]
    exact pow_le_pow_left₀ (by norm_num) p.le _
  have X : ‖critical k c‖*‖dyn c m‖^2 ≤ |A|+1 :=
    (mul_le_mul_of_nonneg_left D (norm_nonneg _)).trans
      (by rw [mul_comm]; linarith only [z,le_abs_self A])
  have J := H h
  unfold R at J
  rw [le_div_iff₀ (by positivity)] at J
  linarith only [J,sq_pos_of_pos v,pow_le_pow_left₀ v.le o 2,
    mul_le_mul_of_nonneg_left X (show 0 ≤ T^2*‖critical k c‖ by positivity)]

/-- On a relative drop, every fixed exponential of the elapsed
time dominates the inverse critical radius by an unbounded factor. -/
public theorem logarithmic (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d : 0 < δ) (t : 1 < L) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n,
      L^(k-n)*‖critical k c‖ ≤ A →
        proximity c n < (1+δ)*proximity c k := by
  obtain ⟨j,p⟩ := pow_unbounded_of_one_lt (4:ℝ) t
  obtain ⟨T,θ,u,v,F⟩ := short_drop s f b (2*j)
  filter_upwards [F δ d,short_scale s b t A p u v] with k G H h n z
  by_contra! a
  obtain ⟨m,l,_,_,o⟩ := G h n a
  apply H h _ m _ o z
  rw [Nat.succ_mul,mul_add,mul_one] at l
  omega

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
