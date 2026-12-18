module

public import MandelbrotArea.SurgeryLocalProductObstruction
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Comparing a transported derivative in both directions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}

public lemma join (h : Crossing S δ c x) (g : Crossing S δ x z) :
    Crossing S δ c z := fun P p j ↦ g P (h P p j) j

public lemma inside (a : c ∈ S) (h : Crossing S δ c x) : x ∈ S :=
  h (· ∈ S) a (fun _ _ _ b _ _ ↦ b)

public theorem compare (K : ℝ) (p : 0 < ι) (a : 0 < ε) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ γ ≤ ε ∧
      ∀ {c x : ℂ} {d : ℝ} {S : Set ℂ} {f : ℂ → ℂ}, 0 < d → c ∈ S →
        (∀ z ∈ S, dist z c ≤ K*d) → Crossing S (γ*d) c x →
        AnalyticOnNhd ℂ f univ →
        (∀ z, Crossing S (ε*d) c z → InjOn f (ball z (ι*d))) →
        dist (f x) (f c) ≤ C*d*‖deriv f c‖ ∧
          ‖deriv f x‖ ≤ C*‖deriv f c‖ ∧ ‖deriv f c‖ ≤ C*‖deriv f x‖ := by
  let γ := min 1 (min ε (ι/16))
  have q : 0 < γ := lt_min one_pos (lt_min a (by positivity))
  have b : γ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have y : 8*γ < ι := by
    have j : γ ≤ ι/16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [j,p]
  obtain ⟨C,h,G⟩ := AdaptiveProduct.move (2*K) q (min_le_left _ _) y
  refine ⟨C,γ,h,q,b,?_⟩
  intro c x d S f t m e j l v
  have V (x) (u : x ∈ S) (z) (w : z ∈ S) : dist z x ≤ 2*K*d := by
    linarith only [dist_triangle_right z x c,e z w,e x u]
  have r := mul_le_mul_of_nonneg_right b t.le
  obtain ⟨z,U⟩ := G t (V c m) j l (fun _ o ↦ v _ (o.enlarge r))
  exact ⟨z,U,(G t (V x (inside m j)) j.reverse l
    (fun _ o ↦ v _ ((join j o).enlarge r))).2⟩

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
