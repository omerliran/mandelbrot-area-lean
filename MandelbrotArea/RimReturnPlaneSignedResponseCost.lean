module

public import MandelbrotArea.RimReturnPlaneSignedResponseDefect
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Correcting the lift around a moving phase origin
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Tangent
open Coupling Concentration

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

public theorem step_cost (Ω : Source c k r R A B δ) (I : n+1 ≤ k)
    (p : dist a c ≤ L) (m : 0 < M) (h : M ≤ R/1024)
    (d : dist x c ≤ M) (t : dist y c ≤ M)
    (u : (quad c)^[n] x = (quad a)^[n] w-tangent c a n)
    (v : y-x = shift c a (n+1)-shift c a n) :
    dist ((quad c)^[n+1] y) ((quad a)^[n+1] w-tangent c a (n+1)) ≤
      charge c R L n*M*‖dyn c (n+1)‖ := by
  rw [dist_comm,dist_eq_norm,translate Ω.returns u v]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (cross Ω (Nat.le_of_succ_le I) p h d) (secant Ω I m h d t)).trans
  rw [v,delta_norm,charge]
  have q := Ω.clear.pos
  have D := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg p 2)
    (show 0 ≤ (M/R)*‖dyn c (n+1)‖*(‖partialSum c (n+1)‖*‖velocity c n‖) by positivity)
  simp only [div_eq_mul_inv] at D ⊢
  linarith only [D]

/-- Solve the new lift at the predicted source, with error relative
to the shifted origin and a multiplicative budget. -/
public theorem correct (Ω : Source c k r R A B δ) (I : n+1 ≤ k)
    (p : dist a c ≤ L) (m : 0 < M) (h : M ≤ R/1024)
    (W : M+3*charge c R L n*M ≤ K) (J : K ≤ R/1024)
    (b : ‖shift c a n‖ ≤ P) (q : ‖shift c a (n+1)‖ ≤ P)
    (u : (quad c)^[n] x = (quad a)^[n] w-tangent c a n)
    (d : dist x (c+shift c a n)+P ≤ M) :
    ∃ y, (quad c)^[n+1] y = (quad a)^[n+1] w-tangent c a (n+1) ∧
      dist y (c+shift c a (n+1))+P ≤ K := by
  let y := x+(shift c a (n+1)-shift c a n)
  let z := c+shift c a (n+1)
  have Y : dist y z = dist x (c+shift c a n) := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    unfold y z
    ring
  have D : dist z c ≤ P := by simpa only [z,dist_eq_norm,add_sub_cancel_left] using q
  have T : dist x c ≤ M := by
    have E := dist_triangle x (c+shift c a n) c
    rw [dist_eq_norm (c+_),add_sub_cancel_left] at E
    linarith only [d,b,E]
  have F := step_cost Ω I p m h T
    (by linarith only [d,Y,D,dist_triangle y z c] : dist y c ≤ M) u
    (show y-x = shift c a (n+1)-shift c a n by unfold y;ring)
  have a₀ := norm_pos_iff.mpr (Ω.returns.nonzero (n+1))
  have r₀ := Ω.clear.pos
  let H := 3*‖dyn c (n+1)‖⁻¹
  have p₀ : 0 < H := by unfold H;positivity
  have A₀ := mul_le_mul_of_nonneg_left F p₀.le
  rw [show H*(charge c R L n*M*‖dyn c (n+1)‖) = 3*charge c R L n*M by
    unfold H;field_simp] at A₀
  have V : P ≤ M := (le_add_of_nonneg_left dist_nonneg).trans d
  have G : ∀ u ∈ ball z (R/256), 1 < H*‖deriv ((quad c)^[n+1]) u‖ := by
    intro u o
    exact Linear.lower_bound Ω.returns (by positivity : 0 < R/16)
      (by rw [show 16*(R/16)=R by ring];exact Ω.injective I)
      u (mem_ball.mpr (by linarith only [r₀,mem_ball.mp o,dist_triangle u z c,D,V,h]))
  obtain ⟨l,E,B₀⟩ := RootFloor.advance p₀ G (x:=y)
    (y:=(quad a)^[n+1] w-tangent c a (n+1))
    (by linarith only [Y,d,W,J,r₀,A₀,dist_nonneg.trans D])
  exact ⟨l,E,by change dist l z+P ≤ K;linarith only [B₀,Y,d,W,A₀]⟩
end Signed
end Tangent
end Allowance
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
