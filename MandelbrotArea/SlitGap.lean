module

public import MandelbrotArea.SlitRigidity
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform strict improvement with a second omitted value

At time two the optimal growth factor is four. If a second omitted
value stays bounded and away from the closed negative real ray, the
factor is uniformly smaller.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public structure Gain (a M ε : ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  test : ∀ {f : ℂ → ℂ} {q : ℂ}, Slit f → q ∉ f '' ball 0 1 →
    ‖q‖ ≤ M → ε ≤ q.re+‖q‖ → ‖f (clock 2)‖ ≤ 4*a

public theorem gain (M : ℝ) (p : 0 < ε) : ∃ a, Gain a M ε := by
  by_contra d
  let r (n : ℕ) := 1 - 1/((n:ℝ)+1)/2
  have b (n : ℕ) : ∃ (f : ℂ → ℂ) (q : ℂ), Slit f ∧ q ∉ f '' ball 0 1 ∧
      ‖q‖ ≤ M ∧ ε ≤ q.re+‖q‖ ∧ 4*r n < ‖f (clock 2)‖ := by
    have v : (0:ℝ) < (n:ℝ)+1 := by positivity
    have e : 1/((n:ℝ)+1) ≤ 1 := (div_le_one v).mpr (by simp)
    have u : 0 < r n := by unfold r; linarith
    have t : r n < 1 := sub_lt_self _ (by positivity)
    by_contra! h
    exact d ⟨r n,u,t,fun {f q} l m a g ↦ h f q l m a g⟩
  choose F Q h m a s v using b
  let L := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨g,j,t⟩ := compact_slit L h
  obtain ⟨q,w⟩ := cluster L Q a
  have u : Tendsto r (L:Filter ℕ) (𝓝 1) := by
    have e : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have k := (e.div_const 2).const_sub 1
    rw [zero_div,sub_zero] at k
    exact k.mono_left (Ultrafilter.of_le _)
  have l := (t _ ref_lt).norm
  have l' := le_of_tendsto_of_tendsto (u.const_mul 4) l
    (Eventually.of_forall fun i ↦ (v i).le)
  have m' := le_of_tendsto l (Eventually.of_forall fun i ↦ (h i).up ref_lt)
  rw [ref_scale] at m'
  have E : ‖g (clock 2)‖ = 4 := by linarith
  have B := ge_of_tendsto ((Complex.continuous_re.continuousAt.tendsto.comp w).add w.norm)
    (Eventually.of_forall s)
  have z := slit_range (p.trans_le B)
  rw [← (slit_rigidity h j t E).image_eq] at z
  exact limit_omission h m t w E z

end
end MandelbrotArea.Univalent
