module

public import MandelbrotArea.RimReturnPlaneBranchFinite
public import MandelbrotArea.SurgeryFlightPressureCoefficients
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
# Polynomial subtraction on windows avoiding the full post set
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
public lemma window_iff : z ∈ window c k (k+1) t ↔ TestedOn c k t z := by
  refine ⟨fun e ↦ ⟨e.2.1,e.1,fun j d ↦ e.2.2 j (Nat.lt_succ_of_le d)⟩,?_⟩
  exact fun e ↦ ⟨e.2.1,e.1,fun j d ↦ e.2.2 j (Nat.le_of_lt_succ d)⟩

public lemma extend (e : TestedOn c k t z) (p : 1 ≤ t) (l : t ≤ R) :
    TestedOn c k R z :=
  window_iff.mp (larger (one_pos.trans_le p) l (window_iff.mpr e))

@[expose] public def majorant (N : ℕ) (t : ℝ) :=
  t^(N+1)*(1+t^2)*(1+t^2+(N+1:ℝ))

public lemma majorant_pos (N : ℕ) (p : 1 ≤ t) : 0 < majorant N t := by
  have a := one_pos.trans_le p
  unfold majorant; positivity

/-- After subtracting one polynomial independent of the window,
the remaining size at a fixed separation is bounded by a multiple of A. -/
public structure Tame (c : ℂ) (k : ℕ) (H : ℂ → ℂ) (N : ℕ) (A : ℝ) : Prop where
  nonnegative : 0 ≤ A
  analytic : ∀ t : ℝ, 1 ≤ t → ∀ z, TestedOn c k t z → AnalyticAt ℂ H z
  bound : ∃ b : Fin (N+1) → ℂ, ∀ t : ℝ, 1 ≤ t → ∀ z, TestedOn c k t z →
    ‖H z-poly b z‖ ≤ majorant N t*A

namespace Tame
variable (h₀ : Tame c k H N A)
include h₀

public lemma mono (w : A ≤ B) : Tame c k H N B := by
  obtain ⟨b,t⟩ := h₀.bound
  exact ⟨h₀.nonnegative.trans w,h₀.analytic,b,fun _ p _ m ↦
    (t _ p _ m).trans (mul_le_mul_of_nonneg_left w (majorant_pos N p).le)⟩

public lemma add (v : Tame c k G N B) : Tame c k (fun z ↦ H z+G z) N (A+B) := by
  obtain ⟨b,t⟩ := h₀.bound
  obtain ⟨a,s⟩ := v.bound
  refine ⟨add_nonneg h₀.nonnegative v.nonnegative,fun r p z m ↦
    (h₀.analytic r p z m).add (v.analytic r p z m),b+a,?_⟩
  intro r p z m
  have d : poly (b+a) z = poly b z + poly a z := by
    simp only [poly,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  rw [d,add_sub_add_comm,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (t r p z m) (s r p z m))

public lemma scalar (x : ℂ) : Tame c k (fun z ↦ x*H z) N (‖x‖*A) := by
  obtain ⟨b,t⟩ := h₀.bound
  refine ⟨mul_nonneg (norm_nonneg _) h₀.nonnegative,fun r p z m ↦
    analyticAt_const.mul (h₀.analytic r p z m),x • b,?_⟩
  intro r p z m
  have d : poly (x • b) z = x*poly b z := by
    simp only [poly,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [d,← mul_sub,norm_mul,mul_left_comm (majorant N r)]
  exact mul_le_mul_of_nonneg_left (t r p z m) (norm_nonneg _)

public lemma sub (v : Tame c k G N B) : Tame c k (fun z ↦ H z-G z) N (A+B) := by
  simpa [sub_eq_add_neg] using h₀.add (v.scalar (-1))

end Tame

public lemma zero (c : ℂ) (k N : ℕ) : Tame c k (fun _ ↦ 0) N 0 := by
  refine ⟨le_rfl,fun _ _ _ _ ↦ analyticAt_const,0,?_⟩
  simp [poly]

public lemma total {I : Finset ι} {D : ι → ℝ} (m : ∀ j ∈ I, Tame c k (Y j) N (D j)) :
    Tame c k (fun z ↦ ∑ j ∈ I, Y j z) N (∑ j ∈ I, D j) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero c k N
  | @insert j I u h =>
    simp only [Finset.sum_insert u]
    exact (m j (Finset.mem_insert_self _ _)).add
      (h (fun i p ↦ m i (Finset.mem_insert_of_mem p)))

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
