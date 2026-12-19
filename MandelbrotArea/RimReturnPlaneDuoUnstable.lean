module

public import MandelbrotArea.RimReturnPlaneDuoMap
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
# Instability at a close revisit with a uniformly bounded escape time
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

public lemma forced_exit (Ω : Source c k r R A B δ) (t : 1 ≤ T)
    (s : Revisit c k i j T η ε) (l : i ≤ n) (h : n ≤ k)
    (u : (quad c)^[n+m*(j-i)] z = 0) :
    (1/16)*η/(16*T*A) <
      ‖(lagMap c k i j)^[m] (((quad c)^[i] z-critical i c)/critical k c)‖ := by
  rw [iterate_lag Ω.returns,norm_div,← dist_eq_norm,Ω.final]
  by_contra! f
  obtain ⟨x,w,g⟩ := lift_point t Ω.norm (by norm_num : 0 < (1:ℝ)/16) (by norm_num)
    Ω (l.trans h) s.strong s.bounded f
  have Y : x ∈ ball c R :=
    ball_subset_ball (by linarith only [Ω.clear.pos] : (1:ℝ)/16*R ≤ R) w
  apply Ω.clear.avoids n h x Y
  calc
    _ = (quad c)^[n-i] ((quad c)^[i] x) := by rw [← iterate_add_apply,Nat.sub_add_cancel l]
    _ = (quad c)^[n+m*(j-i)] z := by
      rw [g,← iterate_add_apply,show n-i+(i+m*(j-i)) = n+m*(j-i) by omega]
    _ = 0 := u

public theorem instability (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ d : ℝ, 0 < d → ∃ a : ℝ, ∃ N : ℕ, 0 < a ∧
      ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ}, InfiniteReturns c → Shielded c k B →
      Revisit c k i j T η ε → 0 < ε → ε ≤ a →
      ∃ y : ℂ, ∃ m ≤ N, ‖y‖ < d ∧ ρ < ‖(lagMap c k i j)^[m] y‖ := by
  obtain ⟨A,o,F⟩ := FlightWindow.source b
  have v := one_pos.trans_le t
  have w := one_pos.trans_le o
  refine ⟨(1/16)*η/(16*T*A),by positivity,?_⟩
  intro d p
  let ν := min (1/16) (d/(16*T))
  have y : 0 < ν := lt_min (by norm_num) (by positivity)
  have q : 16*ν ≤ 1 := by linarith only [show ν ≤ 1/16 from min_le_left _ _]
  have j : 8*ν*T < d := by
    have G := (le_div_iff₀ (show 0 < 16*T by positivity)).mp
      (show ν ≤ d/(16*T) from min_le_right _ _)
    linarith only [p,G]
  obtain ⟨a,N,h,H⟩ := forced_depth b t e (le_max_left B (A/ν))
  refine ⟨a,N,h,?_⟩
  intro c k i n ε s u g z l
  obtain ⟨m,r,V,x,G,P⟩ := H s u g z l
  obtain ⟨n₀,M,C,U,J,rfl⟩ := indices g.first.le g.last r V
  have Ω := F s u (norm_nonneg _)
  have W : x ∈ ball c (ν*(‖critical k c‖^2/A)) := by
    have X := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_max_right B (A/ν)) dist_nonneg) P
    rw [div_mul_eq_mul_div,div_lt_iff₀ y] at X
    rw [mem_ball,← mul_div_assoc,lt_div_iff₀ w]
    linarith only [X]
  exact ⟨_,M,J,(disk_entry Ω (g.first.le.trans g.last) g.bounded y q W).trans_lt j,
    forced_exit Ω t g C U G⟩

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
