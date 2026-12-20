module

public import MandelbrotArea.RimReturnPlaneMotionRun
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
# One parameter disk for arbitrarily many fixed returns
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

variable {I₀ J₁ : ι → ℕ}

/-- The retained parameter fraction is chosen independently of
the number of lags. The eventual threshold may depend on that
number and on the two bounds along the backward orbit. -/
public theorem run_pull (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (q : 0 < α) (o : α < 1) (n m : ℕ) (u : 1 ≤ A) (p : 0 < K) :
    ∀ᶠ v in l, ∀ {h : ℕ} {R : ℝ} {Z : ℂ → ℂ} {z : ℂ},
      0 < R → Schottky.clear c R (κ₀ v+1) →
      0 < h → h ≤ κ₀ v + m*(J₁ v-I₀ v) → Pull c R h Z →
      Run c (κ₀ v) (J₁ v-I₀ v) n h A K z →
      (quad c)^[n*(J₁ v-I₀ v)] z = Z c →
      ∃ Y, Pull c (α*R) (n*(J₁ v-I₀ v)+h) Y ∧ Y c = z := by
  induction n generalizing α with
  | zero =>
    apply Eventually.of_forall
    intro v h R Z z r₀ _ _ _ V _ E
    simp only [zero_mul,iterate_zero_apply] at E
    rw [zero_mul,Nat.zero_add]
    have S : ball c (α*R) ⊆ ball c R :=
      ball_subset_ball (mul_le_of_le_one_left r₀.le o.le)
    exact ⟨Z,⟨V.ana.mono S,fun a y ↦ V.ends _ (S y)⟩,E.symm⟩
  | succ n ih =>
    obtain ⟨b,j,k⟩ := exists_between o
    have b₁ := q.trans j
    obtain ⟨d,d₀,H⟩ := level_free s f b₀ t e (n+m) u p (div_pos q b₁)
      ((div_lt_one b₁).mpr j)
    filter_upwards [ih b₁ k,w _ d₀,(late_levels s b₀ w).eventually H] with v P g F
    intro h R Z z r₀ J h₀ Q V W E
    let a := J₁ v-I₀ v
    have W' := W.tail
    rw [Nat.succ_mul,iterate_add_apply] at E
    obtain ⟨Y,U,D⟩ := P r₀ J h₀ Q V W' E
    have M : b*R ≤ R := mul_le_of_le_one_left r₀.le k.le
    have C : Schottky.clear c (b*R) (κ₀ v+1) := fun x y ↦ J x (ball_subset_ball M y)
    have X : n*a+h ≤ κ₀ v+(n+m)*a := by
      rw [Nat.add_mul]
      change h ≤ κ₀ v+m*a at Q
      omega
    have A₀ := W'.head
    rw [← D] at A₀
    have T₀ := F g.1 g.2 (mul_pos b₁ r₀) C (Nat.add_pos_right _ h₀) X U A₀.1 A₀.2
    rw [← mul_assoc,div_mul_cancel₀ _ b₁.ne'] at T₀
    have S : ball c (α*R) ⊆ ball c (b*R) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right j.le r₀.le)
    have Y₀ : Pull c (α*R) (n*a+h) Y := ⟨U.ana.mono S,fun x y ↦ U.ends _ (S y)⟩
    have G : a ≤ κ₀ v := (Nat.sub_le _ _).trans g.2.last
    obtain ⟨Z₀,B₁,H₁,_⟩ := deepen (mul_pos q r₀) Y₀ (n:=a) (z:=z)
      (fun x y k l ↦ T₀ _ (ball_subset_closedBall y) _ (l.le.trans G)) D.symm
    have L : (n+1)*a+h = n*a+h+a := by rw [Nat.succ_mul]; omega
    rw [show (n+1)*(J₁ v-I₀ v)+h = n*a+h+a from L]
    exact ⟨Z₀,B₁,H₁⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
