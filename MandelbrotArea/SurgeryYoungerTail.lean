module

public import MandelbrotArea.SurgeryYoungerLast
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A critical derivative comparable with the full derivative of the shifted orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


public theorem along (s : c ∉ attracting) (e : 0 < η) (a : η ≤ 1)
    (l : 0 < d) (o : 0 < ι) (b : ClearDisk c m (ι*d))
    (u : z ∈ Tube c {y | Earlier c (m+1) y} 1 η d)
    (v : 0 < σ) (w : σ ≤ 1) (y : 2*σ ≤ Growth.cut 1 η ι) :
    ∃ j ≤ m+1, σ * ‖dyn c j‖ ≤ 576*‖deriv ((quad c)^[m+1]) z‖ := by
  obtain ⟨i,t,f,g⟩ := Growth.along (no_short_of_out s _) e a le_rfl l o b
    (shorter u) v w (by rwa [mul_one])
  rcases le_total (d*‖deriv ((quad c)^[m]) z‖) ‖(quad c)^[m] z‖ with q|q
  · refine ⟨i+1,Nat.succ_le_succ t,?_⟩
    have j : ‖critical i c‖ ≤ 9*‖(quad c)^[m] z‖ := by linarith only [q,g]
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two,derivative_step]
    linarith only [mul_le_mul f j (norm_nonneg _) (by positivity)]
  refine ⟨0,Nat.zero_le _,?_⟩
  have k := last_value s e a l o b u
  rw [show dyn c 0 = 1 from rfl,norm_one,derivative_step]
  apply le_of_mul_le_mul_left _ l
  linarith only [mul_le_mul_of_nonneg_right q (norm_nonneg ((quad c)^[m] z)),k,mul_pos v l,
    mul_le_mul_of_nonneg_right y l.le]

public theorem lower (A L : ℝ) (a : 1 ≤ A) : ∃ σ : ℝ, 0 < σ ∧
    ∀ {c R n m}, c ∉ attracting → Window c R L n (m+1) → Low c A (m+1) →
      ∃ j ≤ m+1, σ * ‖dyn c j‖ ≤
        576*‖deriv ((quad c)^[m+1]) (critical (n+1) c)‖ := by
  obtain ⟨ι,p,_,h⟩ := clear_at_record (scale_one L) a
  let η := 1/(scale L)^2
  have g := one_pos.trans_le (scale_one L)
  have e : 0 < η := by unfold η; positivity
  have b : η ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (scale_one L))
  have z := Growth.cut_pos e b p
  let σ := min 1 (Growth.cut 1 η ι/2)
  have v : 0 < σ := lt_min one_pos (half_pos z)
  refine ⟨σ,v,fun {c R n m} s u k ↦ ?_⟩
  have q : 0 < dist (critical (n+1) c) c := by
    rw [dist_eq_norm,critical_eq,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow,
      ← critical_eq]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun z ↦ (no_short_of_out s (n+1)).nonzero ?_)
    rw [dyn_succ,z,mul_zero,zero_mul]
  refine Younger.along s e b q p (h (no_short_of_out s _) k q ?_) u.tube v
    (min_le_left _ _) (by linarith only [show σ ≤ _ from min_le_right _ _])
  rintro y ⟨i,j,w⟩
  exact (u.avoid ⟨i,Nat.lt_succ_of_le j,w⟩).1

end Younger

end
end MandelbrotArea.Periods.Surgery
