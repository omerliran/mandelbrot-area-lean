module

public import MandelbrotArea.SurgeryYoungerWindow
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
# Both endpoints of the shift are far from every earlier precritical point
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


@[expose] public def scale (L : ℝ) := size L ^ 2
public lemma scale_one (L : ℝ) : 1 ≤ scale L := one_le_pow₀ (size_one _)

namespace Window
variable (U₀ : Window c R L n m)
include U₀

public theorem avoid (u : Earlier c m z) :
    dist (critical (n+1) c) c ≤ scale L * dist z c ∧
      dist z c ≤ scale L * dist (critical (n+1) c) z := by
  obtain ⟨i,j,e⟩ := u
  obtain ⟨g,h,v⟩ := moving U₀.earlier (j.trans_le U₀.short).le e U₀.pos
  obtain ⟨q,f,k,l⟩ := U₀.ratio j h
  rw [v] at f
  have b : critical (n+1) c-z = (q^2-1)*(z-c) := by
    rw [sub_mul,one_mul,← f]
    ring
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,f,b,norm_mul,norm_pow,norm_mul,scale]
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) k 2) (norm_nonneg _),
    by rw [← mul_assoc]; exact le_mul_of_one_le_left (norm_nonneg _) l⟩

public theorem tube : critical (n+1) c ∈
    Tube c {y | Earlier c m y} 1 (1/(scale L)^2) (dist (critical (n+1) c) c) := by
  refine ⟨by rw [one_mul],fun z h ↦ ?_⟩
  obtain ⟨a,b⟩ := U₀.avoid h
  have p := one_pos.trans_le (scale_one L)
  rw [one_div,inv_mul_le_iff₀ (by positivity),sq,mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b p.le)

end Window

end Younger

end
end MandelbrotArea.Periods.Surgery
