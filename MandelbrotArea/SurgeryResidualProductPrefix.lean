module

public import MandelbrotArea.SurgeryResidualProductRecord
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
# Prefix and suffix as one uniform transport theorem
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

public theorem prefix_path (k : 1 ≤ K) (h : 1 ≤ H) (p : 0 < η) (v : η ≤ 1) (a : 0 < A) :
    ∃ T C ι : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ 0 < ι ∧ ι ≤ 1 ∧
      ∀ {c x : ℂ} {d : ℝ} {m j : ℕ}, c ∉ attracting → 0 < d → x ≠ c →
        Budget c (j+m) K d → Record c m d A T →
        (∀ δ : ℝ, 0 < δ → Crossing (lane c (j+m) H η d) (δ*d) c x) →
        Bridge c x m j C ι d := by
  have o := one_pos.trans_le k
  have y := one_pos.trans_le Span.scale_one
  have t : 0 < 1/(K*Span.scaleCost*A) := by positivity
  obtain ⟨T,α,ε,u,b,q,G⟩ := LocalProduct.station h p v t 1
  obtain ⟨C,l,F⟩ := bridge H (lt_min b p) q (min_le_right _ _)
  refine ⟨T,C,min α η,u,l,lt_min b p,(min_le_right _ _).trans v,?_⟩
  intro c x d m j s V X B R W
  have e := (W ε q).reverse.end_mem (Ne.symm X)
  apply F V e W
  intro z r
  have f : lane c (j+m) H η d ⊆ Tube c {z | Earlier c m z} H η d := by
    intro z w
    refine ⟨w.1,?_⟩
    rintro y ⟨i,b,g⟩
    exact w.2 y (show Earlier c (j+m) y from ⟨i,by omega,g⟩)
  have L := norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have Z : ‖deriv ((quad c)^[m]) c‖ = ‖dyn c m‖ := by rw [(state _ _ _).2.deriv]; rfl
  have I := G s L V (R.allowed s B (by omega) k a) Z.ge (by rw [one_mul,Z])
    (f (inside e r)) (r.mono f)
  exact I.mono (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) V.le))

public theorem through (k : 1 ≤ K) (h : 1 ≤ H) (p : 0 < η) (v : η ≤ 1)
    (a : 0 < A) (e : 0 < σ) :
    ∃ T C α : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ 0 < α ∧
      ∀ {c x : ℂ} {d : ℝ} {m j : ℕ}, c ∉ attracting → 0 < d → x ≠ c →
        Budget c (j+m) K d → Record c m d A T →
        (∀ δ : ℝ, 0 < δ → Crossing (lane c (j+m) H η d) (δ*d) c x) →
        (quad c)^[j+m] x = 0 →
        Allowed c (critical (j+m) c) j (σ*d*‖dyn c (j+m)‖) (C*(d*‖dyn c (j+m)‖)) →
        InjOn ((quad c)^[j+m]) (ball x (α*d)) := by
  obtain ⟨T,L,ι,w,l,r,q,g⟩ := prefix_path k h p v a
  obtain ⟨C,α,o,t,f⟩ := suffix l r q e
  exact ⟨T,C,α,w,o,t,fun s E X B u Y ↦ f s E (g s E X B u Y)⟩

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
