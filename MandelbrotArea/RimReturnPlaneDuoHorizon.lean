module

public import MandelbrotArea.RimReturnPlaneDuoSpacing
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
# A uniform time interval before a new orbit position can occur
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- The constant is independent of m and of the two observation times.
Each additional block has length k+1-i, not merely the return lag. -/
public theorem horizon (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ L : ℝ, 1 < L ∧ ∀ {c : ℂ} {i j k m n : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → L^(m+1)*ε ≤ 1 → n ≤ k+m*(k+1-i) →
      ∃ w ≤ k, dist (Moment.point c k n) (Moment.point c k w) ≤
        L^(m+1)*ε*‖Moment.point c k n‖ := by
  obtain ⟨A,a,H⟩ := FlightWindow.source b
  obtain ⟨N,_,G⟩ := spacing b t a e
  let w := min 1 (η/(16*T*A))
  have y := one_pos.trans_le t
  have p := one_pos.trans_le a
  have q : 0 < w := by unfold w;positivity
  have z : w ≤ 1 := min_le_left _ _
  have u : w ≤ η/(16*T*A) := min_le_right _ _
  let D := 1+8*T/w
  have d : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  let L := 16/w * D^N
  have W : 1 < 16/w := (lt_div_iff₀ q).mpr (by linarith)
  have F : 1 < L := W.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ d))
  refine ⟨L,F,?_⟩
  intro c i j k m n ε s S R f r l
  have Ω := H s S (norm_nonneg _)
  have C (a : ℕ) (g : 1 ≤ a) (h : a ≤ m+1) : 16*(D^(a*N)*ε) ≤ w := by
    have v : 16/w ≤ (16/w)^a := by
      simpa only [pow_one] using pow_le_pow_right₀ W.le g
    have Q := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ F.le h) f.le
    have I := Q.trans r
    rw [show L^a = (16/w)^a*D^(a*N) by unfold L;rw [mul_pow,← pow_mul,mul_comm N]] at I
    have E := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v
      (pow_nonneg (one_pos.trans_le d).le (a*N))) f.le).trans I
    rw [mul_assoc,div_mul_eq_mul_div,div_le_iff₀ q,one_mul] at E
    exact E
  have Y : 16*(D^N*ε) ≤ w := by simpa using C 1 le_rfl (by omega)
  have J := G Ω R q z u f Y
  have M : n ≤ k+(m+1)*N*(j-i) := by
    have v := Nat.mul_le_mul_left m (show k+1-i ≤ N*(j-i) by omega)
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  obtain ⟨v,V,Y⟩ := reduction Ω t q u R f (C (m+1) (by omega) le_rfl) M
  refine ⟨v,V,Y.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have d₀ : 16/w ≤ (16/w)^(m+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ W.le (show 1 ≤ m+1 by omega)
  rw [show L^(m+1) = (16/w)^(m+1)*D^((m+1)*N) by
    unfold L; rw [mul_pow,← pow_mul,mul_comm N]]
  rw [show 16*(D^((m+1)*N)*ε/w) = 16/w*D^((m+1)*N)*ε by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d₀
    (pow_nonneg (one_pos.trans_le d).le _)) f.le

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
