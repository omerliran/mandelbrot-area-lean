module

public import MandelbrotArea.SurgeryShortLiftFree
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
# A controlled shorter orbit followed by the univalent suffix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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
open ResidualProduct
open ProductPath
open OptimalProduct

public lemma join (h : Backward.Inverse c (critical i c) c i (R/2))
    (t : 64*r^2*‖dyn c i‖ < R)
    (p : 0 < d) (a : ‖(quad c)^[j] x‖ ≤ r) (b : d*‖deriv ((quad c)^[j]) x‖ ≤ r)
    (e : i+j+1 = n) :
    dist ((quad c)^[n] x) (critical i c) ≤ R ∧ d*‖deriv ((quad c)^[n]) x‖ ≤ R := by
  subst n
  have u := (norm_nonneg _).trans a
  have y : dist ((quad c)^[j+1] x) c = ‖(quad c)^[j] x‖^2 := by
    rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have g : 64*dist ((quad c)^[j+1] x) c * ‖dyn c i‖ < R := by
    rw [y]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a 2)
      (norm_nonneg (dyn c i)),t]
  obtain ⟨d₀,d₁⟩ := Stop.injection h g
  constructor
  · rw [Nat.add_assoc,iterate_add_apply _ i (j+1)]
    linarith only [d₀,g,show 0 ≤ dist ((quad c)^[j+1] x) c*‖dyn c i‖ by positivity]
  rw [InnerBridge.Site.chain]
  have q := mul_le_mul a b (by positivity) u
  rw [← sq] at q
  linarith only [mul_le_mul d₁ q (by positivity) (by positivity),
    t,show 0 ≤ r^2*‖dyn c i‖ by positivity]

public lemma width (v : 0 < ε) (u : 0 < R) (g : 0 < ‖dyn c i‖)
    (p : 256*ε*C^2 < 1)
    (w : ‖(quad c)^[j] z‖^2*‖dyn c i‖ ≤ 4*ε*R) :
    ∃ t : ℝ, 0 < t ∧ ‖(quad c)^[j] z‖ ≤ t ∧ 64*(C*t)^2*‖dyn c i‖ < R := by
  let t := Real.sqrt (4*ε*R/‖dyn c i‖)
  have a : 0 < 4*ε*R/‖dyn c i‖ := by positivity
  have b := Real.sq_sqrt a.le
  refine ⟨t,Real.sqrt_pos.2 a,?_,?_⟩
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [show t^2 = _ from b]
    exact (le_div_iff₀ g).mpr w
  unfold t
  rw [mul_pow,b]
  field_simp
  linarith only [p]

end ShortLift

end
end MandelbrotArea.Periods.Surgery
