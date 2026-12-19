module

public import MandelbrotArea.RimReturnPlaneDuoCharge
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
# Exclusion of two successive isolated close pairs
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

variable {S₀ : ℝ → ℕ → Prop}

public lemma incompatible (p : 0 < μ) (h : 0 < C) (e : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
    ∀ {x y : ℂ} {r t : ℝ}, r ≤ ε → t ≤ ε →
    (∀ a : ℂ, x = a*y → μ ≤ C*(Real.sqrt r+‖a‖*Real.sqrt t)+‖a‖*K) →
    (∀ a : ℂ, y = a*x → μ ≤ C*(Real.sqrt t+‖a‖*Real.sqrt r)) → False := by
  let d := min 1 (μ/(2*(K+1)))
  let w := 2/d
  let b := μ/(4*C*(1+w))
  have q : 0 < d := by unfold d; positivity
  have g : 0 < w := by unfold w; positivity
  have j : 0 < b := by unfold b; positivity
  have i : d ≤ w := by
    apply (min_le_left _ _).trans
    change 1 ≤ 2/d
    rw [le_div_iff₀ q,one_mul]
    exact (min_le_left _ _).trans (by norm_num)
  have E : d*(2*(K+1)) ≤ μ :=
    (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp (min_le_right _ _)
  have L : b*(4*C*(1+w)) = μ := div_mul_cancel₀ _ (by positivity)
  have F {r t : ℝ} {a : ℂ} (u : r ≤ b^2) (v : t ≤ b^2) (o : ‖a‖ ≤ w) :
      C*(Real.sqrt r+‖a‖*Real.sqrt t) ≤ μ/4 := by
    have m := (Real.sqrt_le_iff.mpr ⟨j.le,u⟩)
    have n := (Real.sqrt_le_iff.mpr ⟨j.le,v⟩)
    apply (mul_le_mul_of_nonneg_left (add_le_add m (mul_le_mul o n
      (Real.sqrt_nonneg _) g.le)) h.le).trans
    linarith only [L]
  refine ⟨min (1/2) (b^2),by positivity,min_le_left _ _,?_⟩
  intro x y r t u v X Y
  have r₀ := u.trans (min_le_right _ _)
  have t₀ := v.trans (min_le_right _ _)
  obtain ⟨A,a⟩ := norm_gap (x:=x) (y:=y) q (by
    intro z l
    by_contra! b₀
    linarith only [X z l,F r₀ t₀ (b₀.trans i),mul_le_mul_of_nonneg_right b₀ e,E,q,p])
  obtain ⟨D,_⟩ := norm_gap (x:=y) (y:=x) g (by
    intro z l
    by_contra! b₀
    linarith only [Y z l,F t₀ r₀ b₀,p])
  have H := (mul_le_mul_of_nonneg_left D q.le).trans A
  rw [← mul_assoc,show d*w = 2 from mul_div_cancel₀ _ q.ne'] at H
  linarith only [H,norm_pos_iff.mpr a]

/-- At sufficiently small shielded scales, two successive isolated collisions
contradict failure of coverage. The parameter derivatives are unrestricted. -/
public theorem separate (s : InfiniteReturns c) (v : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) (q : Access c 1 S₀) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
    ∀ {k i j n m : ℕ}, ‖critical k c‖ < r → Shielded c k B → S₀ r k →
      Pair c k i j T σ ε → Pair c k n m T σ ε → j ≤ n → False := by
  obtain ⟨r,μ,C,K,u,h,a,y,H⟩ := charge_gap s v b t p q
  obtain ⟨ε,d,z,F⟩ := incompatible h a y
  refine ⟨r,ε,u,d,?_⟩
  intro k i j n m l w x A D E
  apply F (x:=changeAt c i j) (y:=changeAt c n m) A.small D.small
  · intro g e
    have V := H l w x (A.relax z) (D.first.le.trans D.last) D.last (D.small.trans z) e
    exact V.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by split <;> first | exact le_rfl | exact y) (norm_nonneg _)))
  intro g e
  have V := H l w x (D.relax z) (A.first.le.trans A.last) A.last (A.small.trans z) e
  simpa only [ite_eq_left (And.intro (A.first.le.trans E) E),mul_zero,add_zero] using V

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
