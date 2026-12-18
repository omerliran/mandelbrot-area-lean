module

public import MandelbrotArea.LandingLevels
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Minimizing an exponentially weighted derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

variable {u : ℝ}

@[expose] public def cost (c : ℂ) (u : ℝ) (n : ℕ) := u^n * ‖dyn c n‖

public lemma cost_pos (s : InfiniteReturns c) (a : 1 ≤ u) (n : ℕ) :
    0 < cost c u n := mul_pos (pow_pos (by linarith) _) (norm_pos_iff.mpr (s.nonzero _))

public lemma cost_base (a : 1 ≤ u) (n : ℕ) : ‖dyn c n‖ ≤ cost c u n :=
  le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ a)

public lemma infimum (s : InfiniteReturns c) (a : 1 < u) :
    ∃ n, ∀ i, cost c u n ≤ cost c u i := by
  have w : 0 < u := by linarith
  have v := (tendsto_pow_const_div_const_pow_of_one_lt 3 a).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N,b⟩ := eventually_atTop.mp (v.eventually_lt_const (by positivity : 0 < 1/u))
  obtain ⟨n,p,t⟩ := Finset.exists_min_image (Finset.range (N+1)) (cost c u)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨n,fun i ↦ ?_⟩
  rcases le_or_gt i N with l|l
  · exact t i (Finset.mem_range.mpr (by omega))
  have g := b i l.le
  change (↑(i+1:ℕ):ℝ)^3/u^(i+1) < 1/u at g
  rw [Nat.cast_add,Nat.cast_one,pow_succ,div_lt_div_iff₀ (by positivity) w,one_mul] at g
  have d := lt_of_mul_lt_mul_right g w.le
  calc
    cost c u n ≤ cost c u 0 := t _ (Finset.mem_range.mpr (Nat.succ_pos _))
    _ = 1 := by simp [cost,first]
    _ ≤ _ := (cubic (no_short s _)).trans (mul_le_mul_of_nonneg_right d.le (norm_nonneg _))

public lemma arbitrarily_low (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B)
    (a : 0 < ε) : ∃ j, ‖dyn c j‖ < ε := by
  obtain ⟨r,p,l⟩ := (alternative s).resolve_left d
  obtain ⟨j,_,_,b⟩ := (l r p le_rfl ε a).exists
  exact ⟨j,b⟩

public structure Minimum (c : ℂ) (u : ℝ) (n : ℕ) : Prop where
  tilt : 1 < u
  lower : ∀ i, cost c u n ≤ cost c u i

public theorem minimum (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B)
    (a : 0 < ε) : ∃ u n, Minimum c u n ∧ u < 1 + ε ∧ cost c u n < ε := by
  obtain ⟨j,t⟩ := arbitrarily_low s d a
  have v : Tendsto (fun u : ℝ ↦ cost c u j) (𝓝[>] 1) (𝓝 ‖dyn c j‖) := by
    have l := (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Ioi 1))).pow j
    simpa [cost] using l.mul (tendsto_const_nhds (x:=‖dyn c j‖))
  have w : ∀ᶠ u : ℝ in 𝓝[>] 1, u ∈ Ioi 1 := self_mem_nhdsWithin
  obtain ⟨u,l,g,m⟩ := (w.and ((v.eventually_lt_const t).and
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by linarith : (1:ℝ) < 1+ε)))).exists
  obtain ⟨n,b⟩ := infimum s l
  exact ⟨u,n,⟨l,b⟩,m,(b j).trans_lt g⟩

end Landing

end
end MandelbrotArea.Periods.Ramified
