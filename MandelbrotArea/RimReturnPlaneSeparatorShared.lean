module

public import MandelbrotArea.RimReturnPlaneSeparatorGuarded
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
# Moving a common precritical point up to sign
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

namespace GuardedLag
variable {σ₁ : ι → ℂ}

public lemma sign_dist (h : o ^ 2 = 1) (z y : ℂ) : dist (o*z) y = dist z (o*y) := by
  have e : o*(o*y) = y := by rw [← mul_assoc,← pow_two,h,one_mul]
  rw [dist_eq_norm,dist_eq_norm,← one_mul ‖z-o*y‖,← unit_sign h,← norm_mul,
    mul_sub,e]

public lemma sign_div (h : o ^ 2 = 1) (z y : ℂ) : o*z/y = z/(o*y) := by
  have a : o ≠ 0 := norm_pos_iff.mp ((unit_sign h).symm ▸ one_pos)
  by_cases b : y = 0
  · simp [b]
  field_simp
  simp only [h,one_mul]

/-- Transport one zero and its reflection. Both stay close relative
to their respective visits on the entire closed subdisk. -/
public theorem shared (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ v in l, ∃ m : ℕ, 0 < m ∧ m ≤ M ∧
      ∀ a ∈ closedBall c (α*proximity c (κ₀ v)), ∃ z,
        (quad a)^[m*(J₁ v-I₀ v)] z = 0 ∧
        dist (z / critical (I₀ v) a) 1 ≤ ε ∧
        dist (z / (σ₁ v * critical (J₁ v) a)) 1 ≤ ε := by
  obtain ⟨β₁,x,y⟩ := exists_between q
  obtain ⟨d,d₀,F⟩ := follow_root u (2*α/(β₁-α))
  let δ := min (d/4) (1/2)
  have r : 0 < δ := by unfold δ; positivity
  obtain ⟨M,G⟩ := w.roots _ r
  refine ⟨M,?_⟩
  filter_upwards [G,w.near _ r,w.step,w.room _ (p.trans x) y (M+1)] with v g A b J
  obtain ⟨m,e,t,z,Z,V⟩ := g
  have a₀ := b.1
  have n := Nat.mul_pos e (Nat.sub_pos_of_lt a₀)
  have P := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have C := slice_core s (κ₀ v) x
  have L := Nat.mul_le_mul_right (J₁ v-I₀ v) t
  rw [Nat.add_mul,one_mul] at J
  obtain ⟨Y,U,T₀⟩ := Punctures.extend J (mem_ball_self (mul_pos (p.trans x) P))
    (by omega) Z
  have I := norm_nonneg (critical (I₀ v) c)
  have D := mul_le_mul_of_nonneg_right (show δ ≤ d/4 from min_le_left ..) I
  have O := mul_le_mul_of_nonneg_right (show δ ≤ 1/2 from min_le_right ..) I
  have B₀ := dist_triangle (critical (I₀ v) c) (σ₁ v * critical (J₁ v) c) 0
  rw [dist_zero_right,dist_zero_right,norm_mul,unit_sign b.2,one_mul,dist_comm] at B₀
  have X := F C (mul_pos p P).le n U J (i:=I₀ v) (by omega)
    (by rw [T₀];linarith only [V,D,mul_nonneg d₀.le I])
  have W := F C (mul_pos p P).le n (signed_motion b.2 n U) J (i:=J₁ v) (by omega)
    (by
      rw [T₀,sign_dist b.2]
      have H : ‖critical (I₀ v) c‖ ≤ 2*‖critical (J₁ v) c‖ := by linarith only [B₀,O,A]
      linarith only [dist_triangle_right z (σ₁ v * critical (J₁ v) c) (critical (I₀ v) c),
        V,A,D,mul_le_mul_of_nonneg_left H d₀.le])
  refine ⟨m,e,t,fun a h ↦ ⟨Y a,U.ends a (C.inside h),X _ h,?_⟩⟩
  rw [← sign_div b.2]
  exact W _ h

end GuardedLag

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
