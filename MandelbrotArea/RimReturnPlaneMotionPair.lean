module

public import MandelbrotArea.RimReturnPlaneMotionNear
public import MandelbrotArea.RimReturnPlaneMotionRepeat
public import MandelbrotArea.RimReturnPlaneMotionBasis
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
# Two close positions in a backward orbit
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

/-- Backward orbits that spend at least two steps near the
marked visit. The terminal target moves on the same fraction of
the parameter disk for every accuracy. -/
@[expose] public def Approach (l : Filter ι) (c : ℂ) (κ I J : ι → ℕ) (d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ n m : ℕ, ∃ A K : ℝ, 1 ≤ A ∧ 0 < K ∧
    ∀ᶠ v in l, ∃ h : ℕ, ∃ z : ℂ, ∃ Y : ℂ → ℂ,
      0 < h ∧ h ≤ κ v+m*(J v-I v) ∧ Pull c (d*proximity c (κ v)) h Y ∧
      Run c (κ v) (J v-I v) (n+1) h A K z ∧ (quad c)^[(n+1)*(J v-I v)] z = Y c ∧
      dist z (critical (I v) c) ≤ ε*‖critical (κ v) c‖ ∧
      dist ((quad c)^[J v-I v] z) (critical (I v) c) ≤ ε*‖critical (κ v) c‖

/-- The two nearby positions can both be continued to a common
disk, where they stay close in relative coordinates. -/
public theorem close_pair (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < d) (o : d ≤ 1) (u : Approach l c κ₀ I₀ J₁ d) (x : 0 < ε) :
    ∀ᶠ v in l, ∀ a ∈ closedBall c (d*proximity c (κ₀ v)/8), ∃ y : ℂ,
      dist y 1 ≤ ε ∧ dist (relativeMap a (I₀ v) (J₁ v) y) 1 ≤ ε := by
  obtain ⟨δ,y,H⟩ := near_pull s f b₀ t e w x
  obtain ⟨n,m,A,K,a₀,b₁,U⟩ := u δ y
  have P := run_pull s f b₀ t e w (by norm_num : (0:ℝ) < 1/2) (by norm_num) (n+1) m a₀ b₁
  filter_upwards [P,H (n+1+m) _ _ a₀ b₁,U,w _ one_pos] with v G F J g
  obtain ⟨h,z,Y,N,L,B₁,Q,E,X,Y₁⟩ := J
  let R := d*proximity c (κ₀ v)
  let q := J₁ v-I₀ v
  have r := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have D : 0 < R := mul_pos p r
  have C : Schottky.clear c R (κ₀ v+1) := fun b i ↦
    gap_clear c _ b (ball_subset_ball (mul_le_of_le_one_left r.le o) i)
  obtain ⟨Z,V,Zc⟩ := G D C N L B₁ Q E
  have S : Schottky.clear c (1/2*R) (κ₀ v+1) :=
    fun b i ↦ C _ (ball_subset_ball (by linarith only [D]) i)
  let W := fun b ↦ (quad b)^[q] (Z b)
  have T₀ : Pull c (1/2*R) (n*q+h) W := by
    refine ⟨analytic_iterates analyticOnNhd_id V.ana q,?_⟩
    intro b i
    unfold W
    rw [← iterate_add_apply,show n*q+h+q = (n+1)*q+h by rw [Nat.succ_mul]; omega]
    exact V.ends _ i
  have R₁ : (n+1)*q+h ≤ κ₀ v+(n+1+m)*q := by
    change h ≤ κ₀ v+m*q at L
    rw [Nat.add_mul (n+1) m q]
    omega
  have R₂ : n*q+h ≤ κ₀ v+(n+1+m)*q := by rw [Nat.succ_mul] at R₁; omega
  have B₂ := Q.head
  have B₃ := Q.tail.head
  rw [← Zc] at B₂ X B₃ Y₁
  intro a i
  have a₁ : a ∈ closedBall c (1/2*R/4) := by
    rwa [show (1:ℝ)/2*R/4=R/8 by ring]
  have P₁ : critical (I₀ v) a ≠ 0 :=
    C _ (closedBall_subset_ball (by linarith only [D] : (1:ℝ)/2*R/4 < R) a₁)
      _ (Nat.lt_succ_of_le (g.2.first.le.trans g.2.last))
  have D₁ : 0 < 1/2*R := by positivity
  refine ⟨_,F D₁ S (Nat.add_pos_right _ N) R₁ V B₂.1 B₂.2 X _ a₁,?_⟩
  rw [relativeMap,mul_div_cancel₀ _ P₁]
  exact F D₁ S (Nat.add_pos_right _ N) R₂ T₀ B₃.1 B₃.2 Y₁ _ a₁

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
