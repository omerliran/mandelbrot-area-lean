module

public import MandelbrotArea.RimReturnPlaneSeparatorBoth
public import MandelbrotArea.RimReturnGapRingInject
public import MandelbrotArea.RimReturnGapLeapWidth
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
# The first depth entering a single cluster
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

/-- At a fixed scale it suffices that all the short roots lie in
one small cluster. The first depth entering that cluster has a
univalent disk of any prescribed multiple of the scale. -/
public theorem first_disk (a : 1 ≤ C) (b : 32 ≤ T) :
    ∃ U : ℝ, C ≤ U ∧ ∀ {c : ℂ} {h : ℕ} {d : ℝ}, 0 < d →
      (∃ i < h, ∃ z, (quad c)^[i] z = 0 ∧ dist z c ≤ C*d) →
      (∀ {i j : ℕ} {x y : ℂ}, i < h → j < h →
        (quad c)^[i] x = 0 → (quad c)^[j] y = 0 →
        dist x c ≤ U*d → dist y c ≤ U*d → dist x y < d) →
      ∃ i < h, Rescaling.Branch c h i T (T*(2*C*d)) := by
  obtain ⟨K,v,H⟩ := RootRing.injective
  have t : 0 < T := by linarith only [b]
  have p := one_pos.trans_le a
  have w := one_pos.trans_le v
  let A := T*(T*(2*C))*K
  have l : 4*C ≤ A := by
    have o := mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ T*T*2 by nlinarith only [b]) p.le
    calc
      _ ≤ T*(T*(2*C)) := by linarith only [o]
      _ ≤ A := le_mul_of_one_le_right (by positivity) v
  have u : C ≤ 2*A := by linarith only [l,p]
  refine ⟨2*A,u,?_⟩
  intro c h d r X Y
  have M : ∃ j < h, ∃ z, (quad c)^[j] z = 0 ∧ dist z c ≤ 2*A*d := by
    obtain ⟨i,e,z,q,P⟩ := X
    exact ⟨i,e,z,q,P.trans (mul_le_mul_of_nonneg_right u r.le)⟩
  let i := Nat.find M
  obtain ⟨I,y,Z,O⟩ := Nat.find_spec M
  change i < h at I
  change (quad c)^[i] y = 0 at Z
  have J : ∀ j < h, ∀ z, (quad c)^[j] z = 0 → dist z c ≤ 2*A*d → dist z c < 2*C*d := by
    obtain ⟨m,n,x,V,W⟩ := X
    intro j g z U E
    have F := Y g n U V E (W.trans (mul_le_mul_of_nonneg_right u r.le))
    linarith only [W,F,dist_triangle z x c,mul_le_mul_of_nonneg_right a r.le]
  have N := J i I y Z O
  have L := mul_le_mul_of_nonneg_right l r.le
  have D : RootRing.Empty c i (A*d) := by
    refine ⟨by unfold A;positivity,⟨y,mem_closedBall.mpr (by linarith only [L,N,dist_nonneg (x:=y) (y:=c)]),Z⟩,?_,?_⟩
    · intro j q z E P
      exact (Nat.find_min M q) ⟨q.trans I,z,P,by rw [mul_assoc];exact (mem_ball.mp E).le⟩
    · intro z E P
      have G := J i I z P (by rw [mul_assoc];exact (mem_ball.mp E).le)
      linarith only [L,G]
  refine ⟨i,I,by positivity,b,I,?_,y,Z,mul_lt_mul_of_pos_left N t⟩
  convert H D using 2
  unfold A
  field_simp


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
