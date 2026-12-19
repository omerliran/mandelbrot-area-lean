module

public import MandelbrotArea.SurgeryFlightPressureCoefficients
public import MandelbrotArea.SurgeryFlightDeltaVelocity
public import MandelbrotArea.QuadHighSimple
public import MandelbrotArea.QuadHighDouble
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Simultaneous parameter corrections for polynomial approximations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightResponse

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet Prefix Punctures
open Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open FlightPressure
open Pushforward (invDyn poles)
open scoped Classical

variable {D V₀ : Set ℂ} {F G H : ℂ → ℂ} {u p : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ} {b₁ : ℕ → ℂ}
variable {K d η μ ν ρ θ X T : ℝ}

/-- The common simple pole records the parameter coefficient of each
differential. Its residue cancels upon passing to a zero-mass test. -/
@[expose] public def Profile (c : ℂ) (k : ℕ) (R : ℝ) (M : ℂ)
    (b₀ : Fin (N+1) → ℂ) (X : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Budget c M F X ∧ ∀ z, TestedOn c k R z →
    ‖zoom (critical k c) F z + critical k c*M/z - poly b₀ z‖ ≤ X

variable {m₀ m₁ : ℂ} {b₂ : Fin (N+1) → ℂ} {X₁ : ℝ}

public lemma Profile.increase (h : Profile c k R m₀ b₀ X) (e : X ≤ X₁) :
    Profile c k R m₀ b₀ X₁ := by
  obtain ⟨F,b,q⟩ := h
  exact ⟨F,b.increase e,fun z m ↦ (q z m).trans e⟩

public lemma Profile.subtract (h : Profile c k R m₀ b₀ X)
    (q : Profile c k R m₁ b₂ X₁) (v : ℂ) :
    Profile c k R (m₀-v*m₁) (b₀-v • b₂) (X+‖v‖*X₁) := by
  obtain ⟨F,B,H⟩ := h
  obtain ⟨G,C,J⟩ := q
  refine ⟨_,B.subtract C v,?_⟩
  intro z t
  have W : poly (b₀-v • b₂) z = poly b₀ z-v*poly b₂ z := by
    simp only [poly,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,Finset.mul_sum]
  let u := critical k c
  let a := zoom u F z+u*m₀/z-poly b₀ z
  let b := zoom u G z+u*m₁/z-poly b₂ z
  have f : zoom u (fun z ↦ F z-v*G z) z+u*(m₀-v*m₁)/z-poly (b₀-v • b₂) z = a-v*b := by
    unfold a b
    rw [W]
    unfold zoom
    ring
  rw [f]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (H z t) (mul_le_mul_of_nonneg_left (J z t) (norm_nonneg _))

public theorem bound (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ R r : ℝ, 1 ≤ R ∧ 0 < r ∧ ∀ {k : ℕ} {X : ℝ} {b₀ : Fin (N+1) → ℂ},
    ‖critical k c‖ < r → Shielded c k B → 0 ≤ X → Profile c k R 0 b₀ X →
    ∀ j, ‖b₀ j‖ ≤ 2*R*X := by
  obtain ⟨R,r,l,p,T⟩ := FlightPressure.coefficients s h b N
  refine ⟨R,r,l,p,?_⟩
  rintro k X b₀ t W a ⟨F,D,H⟩ j
  simp only [mul_zero,zero_div,add_zero] at H
  have i := T t W D a a H
  rw [show R*(X+X)=2*R*X by ring] at i
  exact le_trans (Finset.single_le_sum (f:=fun j ↦ ‖b₀ j‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) i

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
