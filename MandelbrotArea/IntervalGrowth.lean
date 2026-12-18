module

public import MandelbrotArea.SegmentCoverage
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
# Square growth for an interval pulled through x ↦ x² + c

Write the density as the reciprocal of the distance from the left
endpoint plus the reciprocal of the distance from the right endpoint.
After squaring, the hyperbolic expansion dominates a simple positive
term. The exact remainder is controlled by a real square.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Interval

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

variable {L R A B x y d : ℝ}

@[expose] public def density (A B x : ℝ) := (B-A)/((x-A)*(B-x))

public lemma pos (h : x ∈ Ioo A B) : 0 < density A B x :=
  div_pos (sub_pos.mpr (h.1.trans h.2)) (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))

private lemma identity (m : 0 ≤ L) (h : x ∈ Ioo L R) :
    2*x*density (realMap c L) (realMap c R) (realMap c x) =
      density L R x * (1 + (x-L)*(R-x)/((x+L)*(R+x))) := by
  have s := m.trans_lt h.1
  have u := s.trans h.2
  have a : 0 < x+L := add_pos_of_pos_of_nonneg s m
  have b := sub_pos.mpr h.1
  have d := sub_pos.mpr h.2
  unfold density realMap
  rw [show x^2+c-(L^2+c)=(x-L)*(x+L) by ring,
    show R^2+c-(x^2+c)=(R-x)*(R+x) by ring]
  field_simp
  ring

private lemma lower (m : 0 ≤ L) (h : x ∈ Ioo L R) :
    1/x^2 ≤ (density L R x)^2 * ((x-L)*(R-x)/((x+L)*(R+x))) := by
  have s := m.trans_lt h.1
  have u := s.trans h.2
  have a : 0 < x+L := add_pos_of_pos_of_nonneg s m
  have b := sub_pos.mpr h.1
  have d := sub_pos.mpr h.2
  unfold density
  field_simp
  linarith only [sq_nonneg (x^2-L*R)]

private lemma positive (m : 0 ≤ L) (h : x ∈ Ioo L R) :
    (density L R x)^2 + 2/x^2 ≤
      (2*x*density (realMap c L) (realMap c R) (realMap c x))^2 := by
  rw [identity m h]
  let b := (x-L)*(R-x)/((x+L)*(R+x))
  have a : 1/x^2 ≤ (density L R x)^2 * b := lower m h
  change (density L R x)^2 + 2/x^2 ≤ (density L R x * (1+b))^2
  rw [show 2/x^2=2*(1/x^2) by ring]
  linarith only [a,sq_nonneg (density L R x*b)]

public theorem square (w : RealBounds.Lifts c L R A B) (h : x ∈ Ioo L R) :
    (density L R x)^2 + 2/x^2 ≤ (2*x*density A B (realMap c x))^2 := by
  rcases w with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · exact positive m h
  · have b : -x ∈ Ioo (-R) (-L) := ⟨neg_lt_neg h.2,neg_lt_neg h.1⟩
    have p := positive (c:=c) (neg_nonneg.mpr m) b
    have k : density (-R) (-L) (-x) = density L R x := by unfold density; ring
    rwa [k,neg_sq,show realMap c (-R)=realMap c R by simp [realMap],
      show realMap c (-L)=realMap c L by simp [realMap],
      show realMap c (-x)=realMap c x by simp [realMap],mul_neg,neg_mul,neg_sq] at p

public theorem gain (w : RealBounds.Lifts c L R A B) (h : x ∈ Ioo L R) (d : ℝ) :
    (d*density L R x)^2 + 2*(d/|x|)^2 ≤ (|2*x| * d*density A B (realMap c x))^2 := by
  have u := mul_le_mul_of_nonneg_left (square w h) (sq_nonneg d)
  rw [mul_pow,mul_pow,mul_pow (|2*x|),sq_abs,div_pow,sq_abs]
  rw [mul_pow (2*x)] at u
  simp only [div_eq_mul_inv] at *
  linarith

end Interval

end
end MandelbrotArea.Rigidity
