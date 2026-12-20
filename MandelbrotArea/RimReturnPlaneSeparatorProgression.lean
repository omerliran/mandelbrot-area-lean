module

public import MandelbrotArea.RimReturnPlaneSeparatorEarlyWeak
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
# An early arithmetic progression across a parameter disk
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

/-- The sign is fixed for the entire progression and the entire
parameter disk. Small derivatives are asserted at its center. -/
@[expose] public def Progression (c : ℂ) (k i Q N : ℕ) (β ε : ℝ) : Prop :=
  ∃ o : ℂ, o^2 = 1 ∧ ∀ m : ℕ, 0 < m → m ≤ N →
    ‖dyn c (i+m*Q+1)‖ ≤ ε ∧ ∀ a ∈ closedBall c (β*proximity c k),
      dist (o*(critical (i+m*Q) a / critical k a)) 1 ≤ ε

public lemma Quiet.next_small (s : InfiniteReturns c)
    (h : Quiet c k i Q N β ε) (e : ε ≤ 1) (v : ‖dyn c (i+1)‖ ≤ θ) :
    ‖dyn c (i+Q+1)‖ ≤ 2*θ := by
  have P := h.neutral
  rw [Real.dist_eq,abs_lt,norm_div] at P
  have U := norm_pos_iff.mpr (no_short_of_out s.exceptional_mem.2 (i+1)).nonzero
  have W := (div_le_iff₀ U).mp (show ‖dyn c (i+Q+1)‖ / ‖dyn c (i+1)‖ ≤ 2 by
    linarith only [P.2,e])
  linarith only [W,v]

public theorem align (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (p : 0 < β) (q : β < 1) (u : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧
      ∀ {k i Q N : ℕ} {δ : ℝ}, Shielded c k B → 4*(i+1) ≤ k+1 →
        ‖dyn c (i+1)‖ ≤ t → dist (critical i c) (critical k c) ≤ t*‖critical k c‖ →
        Repeated c k i Q N β t δ → Progression c k i Q N β ε := by
  obtain ⟨θ,e,_,F⟩ := early_weak s b u
  let r := min (1/2) (min θ (ε/4))
  have y : r ≤ 1/2 := min_le_left ..
  have a : r ≤ θ := (min_le_right ..).trans (min_le_left ..)
  have d : r ≤ ε/4 := (min_le_right ..).trans (min_le_right ..)
  have g : 0 < r := by unfold r; positivity
  obtain ⟨w,l,G⟩ := uniform_flat s f b (by norm_num : (1:ℝ) ≤ 2) q g
  let t := min r w
  have v : t ≤ r := min_le_left ..
  refine ⟨t,lt_min g l,by linarith only [v,d,u],?_⟩
  intro k i Q N δ K L E X A
  have R := norm_pos_iff.mpr (s.no_center k)
  have Y : ‖critical i c‖ ≤ 2*‖critical k c‖ := by
    rw [dist_eq_norm] at X
    linarith only [X,norm_sub_norm_le (critical i c) (critical k c),
      mul_le_mul_of_nonneg_right (v.trans y) R.le,R]
  rw [dist_comm] at X
  have Z := (G K (by omega : i < k) le_rfl Y
    (X.trans (mul_le_mul_of_nonneg_right (min_le_right ..) R.le))).2
  obtain ⟨o,O,H⟩ := A.passes
  have D (m : ℕ) (j : 0 < m) (h : m ≤ N) (x : ℂ)
      (w : x ∈ closedBall c (β*proximity c k)) :
      dist (o*(critical (i+m*Q) x / critical k x)) 1 ≤ 4*r :=
    change_reference g y (((H x w).2 m j h).trans v) (Z x w).le
  have W (m : ℕ) (j : 0 < m) (h : m ≤ N) :
      dist (o*critical (i+m*Q) c) (critical k c) ≤ 4*θ*‖critical k c‖ :=
    (to_position (s.no_center k) (D m j h c
      (mem_closedBall_self (mul_pos p (proximity_pos s.exceptional_mem.2 k)).le))).trans
        (mul_le_mul_of_nonneg_right (by linarith only [a]) R.le)
  refine ⟨o,O,?_⟩
  intro m j h
  have W₁ := W 1 one_pos (j.trans_le h)
  rw [one_mul] at W₁
  have W₂ := (Nat.mul_le_mul_right Q h).trans A.early
  have W₃ := A.short
  exact ⟨F K (by omega) O
    (A.toQuiet.next_small s (by linarith only [v,y]) (E.trans (v.trans a))) W₁ (W m j h),
    fun x l₀ ↦ (D m j h x l₀).trans (by linarith only [d])⟩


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
