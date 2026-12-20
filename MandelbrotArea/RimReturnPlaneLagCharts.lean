module

public import MandelbrotArea.RimReturnPlaneLagNonresonant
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
# Commuting rescaled iterates on a common chart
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

public lemma zoom_entire (c x : ℂ) (q : ℕ) (d : ℝ) :
    AnalyticOnNhd ℂ (Rotor.zoom c x q d) univ := by
  intro z _
  have a : AnalyticAt ℂ (fun w ↦ x + (d:ℂ)*w) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact (((iterate_entire c q _ (mem_univ _)).comp a).sub analyticAt_const).div_const

public lemma zoom_point (p : 0 < d) (q : ℕ) (x y c : ℂ) (z : ℂ)
    (W : x+(d:ℂ)*z = y) :
    ‖Rotor.zoom c x q d z‖ = dist ((quad c)^[q] y) x/d ∧
    deriv (Rotor.zoom c x q d) z = mulAt c y q := by
  have a : HasDerivAt (fun w ↦ x + (d:ℂ)*w) (d:ℂ) z := by
    simpa using (((hasDerivAt_id' z).const_mul (d:ℂ)).const_add x)
  have t := (state c y q).2.scomp_of_eq z a W.symm
  have e := ((t.sub_const x).div_const (d:ℂ)).deriv
  refine ⟨?_,e.trans ?_⟩
  · rw [Rotor.zoom,W,norm_div,← dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg p.le]
  rw [smul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  rfl

public lemma zoom_pair (p : 0 < d) (c x : ℂ) (q n : ℕ) (z : ℂ) :
    Rotor.zoom c x q d (Rotor.zoom c x n d z) =
      Rotor.zoom c x n d (Rotor.zoom c x q d z) := by
  have b := Complex.ofReal_ne_zero.mpr p.ne'
  simp only [Rotor.zoom,mul_div_cancel₀ _ b,add_sub_cancel,← iterate_add_apply]
  rw [Nat.add_comm]

public lemma zoom_scale (p : 0 < d) (x y : ℂ) :
    x+(d:ℂ)*((y-x)/(d:ℂ)) = y ∧ ‖(y-x)/(d:ℂ)‖ = dist y x/d := by
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel,
    norm_div,← dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact ⟨rfl,rfl⟩

public lemma zoom_test (p : 0 < L) (h : ¬ Disk c x q L R σ) :
    ∃ z : ℂ, ‖z‖ ≤ R ∧ σ ≤ dist (Rotor.zoom c x q (L^2) z) z := by
  unfold Disk at h
  push Not at h
  obtain ⟨y,a,e⟩ := h
  have b := sq_pos_of_pos p
  refine ⟨(y-x)/((L^2:ℝ):ℂ),?_,?_⟩
  · rw [(zoom_scale b x y).2,div_le_iff₀ b]
    exact mem_closedBall.mp a
  have J := zoom_dist (x:=x) (q:=q) (c:=c) (z:=y) b 1
  rw [mul_one,iterate_one] at J
  rw [J,mul_comm σ] at e
  exact (lt_of_mul_lt_mul_left e b.le).le

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
