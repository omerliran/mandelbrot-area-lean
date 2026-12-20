module

public import MandelbrotArea.RimReturnPlaneSeparatorPrecision
public import MandelbrotArea.RimReturnPlaneSeparatorUnramified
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
# A short periodic orbit protects a disk against earlier hits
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

open Extension

public lemma safe_radius (t : 1 ≤ T) (p : 0 < κ₁) (w : 32768*κ₁ ≤ 1)
    (v : 1024*κ₁*(T^2+1) ≤ 1) (N : ℕ) :
    ∃ d θ : ℝ, 0 < d ∧ 0 < θ ∧
      ∀ {c : ℂ} {k i : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c → i ≤ k →
        ‖critical i c‖ ≤ T*L → ‖dyn c (i+1)‖ ≤ θ →
        ∃ Q, N*Q ≤ i+1 ∧ Label c k L κ₁ Q ∧
          ∀ h, 0 < h → h ≤ N*Q → ∀ x, (quad c)^[h] x = 0 →
            d*L ≤ dist x (critical i c) := by
  let ε : ℝ := 1/(128*32*(36^N)^2)
  have e : 0 < ε := by unfold ε;positivity
  have r := one_pos.trans_le t
  have t₀ := one_le_pow₀ (n:=2) t
  obtain ⟨ρ,u,θ,g,J⟩ := scaled_turn t₀ p w v e
  let d := min 1 (ε*ρ/(2*T+3))
  have d₀ : 0 < d := by unfold d;positivity
  have D : d*(2*T+3) ≤ ε*ρ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨σ,y,F⟩ := Sweep.Packet.fraction N t₀ g
  refine ⟨d,σ,d₀,y,?_⟩
  intro c k i L B s I X E
  have l := B.pos
  have W : dist (critical (i+1) c) c ≤ T^2*L^2 := by
    rw [square_distance,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) X _
  obtain ⟨j,_,H,G,O,R⟩ := F B s (Nat.succ_pos _) (by omega) E W
  obtain ⟨Q,A,U,β,h,_,z,V,Z⟩ := J B s (by omega) ⟨O,Sweep.Packet.first_le.trans R⟩ W
  refine ⟨Q,(Nat.mul_le_mul_left _ A.le).trans G,U,?_⟩
  intro m o m₁ x Y
  by_contra! M
  have L₀ : ‖critical i c‖ ≤ (T+1)*L := by linarith only [X,l]
  have K := lift_disk (c:=c) l t (min_le_left ..) D L₀ M
  change dist (quad c x) (critical (i+1) c) < ε*ρ*L^2 at K
  have b := u.trans_le h
  have H₀ := V.nonzero (by positivity) N (y:=quad c x) (by
    rw [show β*L^2/64/(32*(36^N)^2) = 2*(ε*β*L^2) by unfold ε;ring]
    linarith only [K,Z,dist_triangle_right (quad c x) z (critical (i+1) c),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h e.le) (sq_nonneg L)])
  apply point_nonzero H₀ (m-1) (by omega)
  rw [point,← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel o,Y]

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
