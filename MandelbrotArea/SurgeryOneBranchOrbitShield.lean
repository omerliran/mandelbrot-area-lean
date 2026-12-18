module

public import MandelbrotArea.SurgeryOneBranchOmitted
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Time-restricted precritical clearance controls the initial critical segment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem orbit_test (s : c ∉ attracting) (b : 1 ≤ B)
    (h : Shield c H m B) : OrbitTest c H m (10^126*B) := by
  let d := dist (critical (period H) c) c
  have e := Cascade.positive s (period H-1)
  rw [Nat.sub_add_cancel (period_pos H)] at e
  have v := one_pos.trans_le b
  let r := Real.sqrt (d/(10^126*B))
  have p : 0 < r := by unfold r d; positivity
  have k : r^2 = d/(10^126*B) := Real.sq_sqrt (by unfold d; positivity)
  have w (z) (a : Earlier c m z) : 10^126*r^2 ≤ dist z c := by
    rw [k]
    apply le_of_mul_le_mul_left _ v
    rw [← mul_assoc,mul_comm B,mul_div_cancel₀ _ (by positivity)]
    exact h _ a
  intro i l
  have q : r ≤ ‖critical i c‖ := by linarith only [earlier_clear s p w l,p]
  have j := pow_le_pow_left₀ p.le q 2
  rw [k,div_le_iff₀' (by positivity)] at j
  exact j

public theorem shielded (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) (b : 1 ≤ B) (k : 1 ≤ K) (q : ℕ) :
    ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → Low c A (p+m) →
      Stage c H m δ → Shield c H m B → ¬Pick c H m δ K q := by
  by_contra! v
  apply w
  apply test s e t (one_pos.trans_le a)
    (show 1 ≤ 10^126*B by linarith only [b]) (k.trans (le_max_left K B)) q
  refine v.mono ?_
  rintro p ⟨H,m,rfl,h,U₀,V,⟨i,l,g,y,r,f⟩⟩
  have z : 0 < (1+δ)*dist c (central H).val := by have := center_dist_pos s.2 H; positivity
  have j := V (g c) ⟨i,l,y.ends _ (mem_ball_self z)⟩
  exact ⟨H,m,rfl,h,U₀,⟨i,l,g,y,r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
    j.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg),f⟩,orbit_test s.2 b V⟩

end OneBranch

end
end MandelbrotArea.Periods.Surgery
