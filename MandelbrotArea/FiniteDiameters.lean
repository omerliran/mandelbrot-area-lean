module

public import MandelbrotArea.ReturnComparison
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Controlling a bounded number of quadratic pullbacks

On a connected set, small diameter of the image under squaring
forces small diameter of the source. Iterating this estimate a
bounded number of times costs no assumptions on the orbit.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

@[expose] public def Narrow (S : Set ℂ) (ε : ℝ) := ∀ x ∈ S, ∀ z ∈ S, dist x z < ε

public lemma opposite (p : 0 < ε) (d : ε/2 ≤ dist x z)
    (v : dist (quad c x) (quad c z) < ε^2/16) : dist x (-z) < ε/8 := by
  rw [dist_eq_norm,quad,quad,add_sub_add_right_eq_sub,show x^2-z^2=(x-z)*(x+z) by ring,
    norm_mul,← dist_eq_norm,← sub_neg_eq_add,← dist_eq_norm] at v
  by_contra! l
  nlinarith [mul_le_mul d l (by positivity) (dist_nonneg (x:=x) (y:=z))]

public lemma quadratic (p : 0 < ε) (a : IsPreconnected S)
    (t : Narrow (quad c '' S) (ε^2/16)) : Narrow S ε := by
  intro x m z v
  by_contra! h
  obtain ⟨y,b,l⟩ := a.intermediate_value m v (continuous_const.dist continuous_id).continuousOn
    (show ε/2 ∈ Icc (dist x (id x)) (dist x (id z)) by
      rw [id_eq,id_eq,dist_self]; exact ⟨(half_pos p).le,by linarith⟩)
  change dist x y = ε/2 at l
  have u (y) (b : y ∈ S) (d : ε/2 ≤ dist x y) :=
    opposite p d (t _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ b))
  have i := dist_triangle_left (-y) (-z) x
  rw [dist_neg_neg] at i
  linarith [u y b l.ge,u z v (by linarith),dist_triangle x y z]

public theorem finite (c : ℂ) (n : ℕ) (p : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ j ≤ n, ∀ S, IsPreconnected S →
      Narrow ((quad c)^[j] '' S) σ → Narrow S ε := by
  induction n generalizing ε with
  | zero =>
    refine ⟨ε,p,fun j l S _ t ↦ ?_⟩
    simpa [Nat.eq_zero_of_le_zero l] using t
  | succ n ih =>
    obtain ⟨δ,b,r⟩ := ih (by positivity : 0 < ε^2/16)
    refine ⟨min δ ε,lt_min b p,fun j l S a h ↦ ?_⟩
    cases j with
    | zero =>
      simp only [iterate_zero,image_id] at h
      exact fun x i y m ↦ (h _ i _ m).trans_le (min_le_right _ _)
    | succ j =>
      rw [iterate_succ,image_comp] at h
      exact quadratic p a (r j (by omega) _ (a.image (quad c)
        (entire c 1).continuous.continuousOn) (fun x i y m ↦
          (h x i y m).trans_le (min_le_left _ _)))

@[expose] public def Shrinks (c y : ℂ) (R : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ S, IsPreconnected S →
    MapsTo ((quad c)^[n]) S (ball y R) → Narrow S ε

end
end MandelbrotArea.Periods.Renorm.Contraction
