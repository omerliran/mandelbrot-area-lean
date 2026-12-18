module

public import MandelbrotArea.CubicVacancy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing a finite group of repeated center zeros

Normalize each factor at the test point. The quotient at any removed
center retains the exact contribution of the incomplete circuit.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


@[expose] public def piece (c : ℂ) (n : ℕ) (G : ↑components) (x : ℂ) : ℂ :=
  ((x-(central G).val)/(c-(central G).val))^(n/period G)

@[expose] public def block (c : ℂ) (n : ℕ) (I : Finset (↑components)) (x : ℂ) : ℂ :=
  ∏ G ∈ I, piece c n G x

@[expose] public def mass (n : ℕ) (I : Finset (↑components)) :=
  ∑ G ∈ I, n/period G

public lemma central_separate (t : H ≠ G) : (central H).val ≠ (central G).val := by
  intro e
  apply t
  rw [← central_spec H,← central_spec G,show central H = central G from Subtype.ext e]

public lemma sub_center (s : c ∉ attracting) (G : ↑components) : c-(central G).val ≠ 0 :=
  sub_ne_zero.mpr (dist_pos.mp (center_dist_pos s G))

public lemma piece_ne (s : c ∉ attracting) (h : x ≠ (central G).val) (n : ℕ) :
    piece c n G x ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr h) (sub_center s _))

public lemma piece_analytic (c : ℂ) (n : ℕ) (G : ↑components) (x : ℂ) :
    AnalyticAt ℂ (piece c n G) x :=
  by
    unfold piece
    simp only [div_eq_mul_inv]
    exact ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).fun_pow _

public lemma block_analytic (c : ℂ) (n : ℕ) (I : Finset (↑components)) (x : ℂ) :
    AnalyticAt ℂ (block c n I) x := by
  classical
  induction I using Finset.induction_on with
  | empty => unfold block; simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert G I h ih =>
    have e : block c n (insert G I) = fun z ↦ piece c n G z * block c n I z := by
      funext z
      simp only [block,Finset.prod_insert h]
    rw [e]
    exact (piece_analytic c n G x).mul ih

public lemma block_base (s : c ∉ attracting) (I : Finset (↑components)) (n : ℕ) :
    block c n I c = 1 :=
  Finset.prod_eq_one fun G _ ↦ by rw [piece,div_self (sub_center s G),one_pow]

public lemma block_off (s : c ∉ attracting) (u : H ∉ I) (n : ℕ) :
    block c n I (central H) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun G b ↦ piece_ne (G:=G) s
    (central_separate (H:=H) (fun e ↦ u (e.symm ▸ b))) n

public lemma one_factor (s : c ∉ attracting) (H : ↑components) (n : ℕ) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, dyn x n = piece c n H x * g x) ∧
      ‖g (central H)‖ = (dist c (central H).val * jac H)^(n/period H) *
        ‖dyn (central H) (n%period H)‖ := by
  obtain ⟨g,u,e,a⟩ := remove_cycles H n
  refine ⟨fun x ↦ (c-(central H).val)^(n/period H)*g x,fun x ↦
    analyticAt_const.mul (u x),fun x ↦ ?_,?_⟩
  · rw [piece,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (sub_center s H)),← e]
  dsimp only
  rw [norm_mul,norm_pow,← dist_eq_norm,a,mul_pow,mul_assoc]

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
