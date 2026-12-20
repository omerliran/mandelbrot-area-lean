module

public import MandelbrotArea.RimReturnPlaneSeparatorChoose
public import MandelbrotArea.RimReturnGapNearRoot
public import MandelbrotArea.RimReturnGapPacketFraction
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
# A controlled periodic orbit and a nearby zero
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

/-- At the critical value scale, we have a periodic point with a
controlled neighborhood and a point mapping to zero one step earlier. -/
public structure Buffer (c z : ℂ) (m : ℕ) (L T δ ε : ℝ) : Prop where
  fixed : (quad c)^[m+1] z = z
  repels : 1 ≤ ‖mulAt c z (m+1)‖
  separation : L^2/4 ≤ dist z c
  control : ∀ w, dist w z < δ*L^2 → dist ((quad c)^[m+1] w) c ≤ (T+2)*L^2
  find : ∃ y, dist y z < ε*L^2 ∧ (quad c)^[m] y = 0

public theorem buffer (t : 1 ≤ T) (a : 0 < ε) (o : ε ≤ 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {k i : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c → i ≤ k →
        ‖dyn c (i+1)‖ ≤ θ → dist (critical (i+1) c) c ≤ T*L^2 →
        ∃ m : ℕ, m+1 ≤ i ∧ b*(m+1) ≤ i+1 ∧
          ∃ z, dist z (critical (i+1) c) < ε*L^2 ∧ Buffer c z m L T δ ε := by
  let κ := 1/(32768*(T+1))
  have p : 0 < κ := by unfold κ; positivity
  have w : 32768*κ ≤ 1 := by unfold κ;field_simp;linarith only [t]
  have v : 1024*κ*(T+1) ≤ 1 := by unfold κ;field_simp;norm_num
  obtain ⟨ρ,g,u,d,l,J⟩ := choose_turn t p w v a
  obtain ⟨N,positive,H⟩ := Sweep.NearlyNeutral.root
    (show 1 ≤ T+1 by linarith only [t]) a κ
  let δ := ρ/64/36^N
  refine ⟨δ,by unfold δ;positivity,?_⟩
  intro b
  obtain ⟨θ,q,F⟩ := Sweep.Packet.fraction ((b+1)*N) t l
  refine ⟨θ,q,?_⟩
  intro c k i L B s I E X
  obtain ⟨j,_,j₀,j₁,j₂,j₃⟩ := F B s (Nat.succ_pos _) (by omega) E X
  obtain ⟨Q,K,Y,z,G,Z⟩ := J B s (by omega) ⟨j₂,Sweep.Packet.first_le.trans j₃⟩ X
  have r := B.pos
  have D : L^2 ≤ dist (critical (i+1) c) c := by
    rw [square_distance]
    exact pow_le_pow_left₀ r.le (B.earlier _ I) _
  have h := mul_le_mul_of_nonneg_right o (sq_nonneg L)
  have W : L^2/4 ≤ dist z c := by
    linarith only [dist_triangle_left (critical (i+1) c) c z,D,Z,h,sq_nonneg L]
  have V : dist z c ≤ (T+1)*L^2 := by
    linarith only [X,Z,dist_triangle z (critical (i+1) c) c,h,sq_nonneg L]
  have O := (Nat.mul_lt_mul_of_pos_left K
    (show 0 < (b+1)*N from Nat.mul_pos (Nat.succ_pos _) (by assumption))).trans_le j₁
  rw [Nat.mul_assoc,Nat.succ_mul] at O
  obtain ⟨h',P,M,y,A,R⟩ := H B s W V Y (by omega) G.fixed G.repels
  have P₀ := Nat.mul_pos P G.pos
  let m := h'*Q-1
  have R₀ : m+1 = h'*Q := Nat.sub_add_cancel P₀
  have M₀ := Nat.mul_le_mul_right Q M
  have M₁ := Nat.mul_le_mul_left b M₀
  have M₂ : m+1 ≤ i := by
    omega
  refine ⟨m,M₂,by rw [R₀];omega,z,Z,?_⟩
  obtain ⟨C,D₁⟩ := G.repeat_fixed h'
  refine ⟨by rw [R₀];exact C,by rw [R₀];exact D₁,W,?_,y,mem_ball.mp A,R⟩
  intro x X₀
  rw [R₀]
  have J₀ := G.repeat_bound M (y:=x) (by
    rw [show ρ*L^2/64/36^N = δ*L^2 by unfold δ;ring]
    exact X₀)
  linarith only [V,J₀,mul_le_mul_of_nonneg_right u (sq_nonneg L),sq_nonneg L,
    dist_triangle ((quad c)^[h'*Q] x) z c]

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
