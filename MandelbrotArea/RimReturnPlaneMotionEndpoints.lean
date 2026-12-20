module

public import MandelbrotArea.RimReturnPlaneMotionBreak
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
# Compact family of possible exits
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

/-- For each accuracy the pass count and the suffix budget are
fixed along the filter. Only the scaled endpoints must lie in the
specified set. -/
@[expose] public def Exits (l : Filter ι) (c : ℂ) (κ I J : ι → ℕ) (r M θ : ℝ)
    (S : Set ℂ) :=
  ∃ n m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in l, ∃ z y : ℂ,
    Crossing c (κ v) (I v) (J v-I v) n r M θ z y ∧ y/critical (κ v) c ∈ S ∧
    ∃ h : ℕ, 0 < h ∧ h ≤ m*(J v-I v) ∧ (quad c)^[h] y = 0 ∧ ‖mulAt c y h‖ ≤ K

public lemma choose_pass (L : Ultrafilter ι) (P : ℕ → ι → Prop)
    (s : ∀ᶠ v in (L:Filter ι), ∃ n ≤ m, P n v) :
    ∃ n, ∀ᶠ v in (L:Filter ι), P n v := by
  by_contra! f
  have w := (eventually_all_finite (l:=(L:Filter ι)) (finite_Iic m)
    (p:=fun n v ↦ ¬ P n v)).mpr (fun n _ ↦ f n)
  obtain ⟨v,⟨n,q,y⟩,g⟩ := (s.and w).exists
  exact g n q y

public theorem exits_all (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < r) (a : 1 ≤ M) (u : r ≤ R)
    (j : ∀ᶠ v in (L:Filter ι), (M+1)*r*‖critical (κ₀ v) c‖ < ‖critical (I₀ v) c‖)
    (H : ∀ᶠ v in (L:Filter ι),
      LocalStep c (I₀ v) (J₁ v-I₀ v) ‖critical (κ₀ v) c‖ R M r)
    (x : 0 < θ) (y : θ < r) :
    Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ (closedBall 0 ((M+1)*r+T)) := by
  obtain ⟨m,K,_,k,F⟩ := nearby_hits L s b₀ t e w x
  let P (n : ℕ) (v : ι) := ∃ z Y : ℂ,
    Crossing c (κ₀ v) (I₀ v) (J₁ v-I₀ v) n r M θ z Y ∧
    Y/critical (κ₀ v) c ∈ closedBall (0:ℂ) ((M+1)*r+T) ∧
    ∃ h : ℕ, 0 < h ∧ h ≤ m*(J₁ v-I₀ v) ∧ (quad c)^[h] Y = 0 ∧
      ‖mulAt c Y h‖ ≤ 16^m*K
  suffices U : ∀ᶠ v in (L:Filter ι), ∃ n ≤ m, P n v by
    obtain ⟨n,N⟩ := choose_pass L P U
    exact ⟨n,m,16^m*K,by positivity,N⟩
  filter_upwards [j,H,F,w _ one_pos] with v G V U g
  obtain ⟨z,Z,C,D,E⟩ := U
  obtain ⟨n,l,Y,B₁,A,B₂,B₃⟩ := first_exit V u y k a G (s.no_center _) Z C D E p
  refine ⟨n,l,z,Y,B₁,?_,_,Nat.mul_pos (Nat.sub_pos_of_lt A) (Nat.sub_pos_of_lt g.2.first),
    Nat.mul_le_mul_right _ (Nat.sub_le ..),B₂,B₃⟩
  have S := norm_pos_iff.mpr (s.no_center (κ₀ v))
  have W := g.2.bounded
  have Y₀ := B₁.outer
  rw [Moment.point,norm_div,div_le_iff₀ S] at W
  rw [mem_closedBall_zero_iff,norm_div,div_le_iff₀ S]
  rw [dist_eq_norm] at Y₀
  linarith only [Y₀,W,norm_le_norm_sub_add Y (critical (I₀ v) c)]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
