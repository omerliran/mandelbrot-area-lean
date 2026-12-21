module

public import MandelbrotArea.RadialSumPackingRectangle
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# Passing from average energy to a limiting displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

/-- The total squared size on every sufficiently late interval has
the given linear bound up to a constant term. -/
@[expose] public def Average (V : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∃ B : ℝ, ∀ K : ℕ,
    ∑ n ∈ Finset.Ico N (N+K), V n ≤ B+(K:ℝ)*C

namespace Average

variable {a b : ℕ → ℝ}

public lemma add (u : Average a C) (v : Average b D) :
    Average (fun i ↦ a i+b i) (C+D) := by
  filter_upwards [u,v] with n t l
  obtain ⟨r,q⟩ := t
  obtain ⟨s,p⟩ := l
  refine ⟨r+s,fun k ↦ ?_⟩
  rw [Finset.sum_add_distrib]
  linarith only [q k,p k]

public lemma scale (u : Average a C) (v : 0 ≤ D) : Average (fun i ↦ D*a i) (D*C) := by
  filter_upwards [u] with n t
  obtain ⟨r,q⟩ := t
  refine ⟨D*r,fun k ↦ ?_⟩
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (q k) v]

public lemma mono (u : Average a C) (v : ∀ n, b n ≤ a n) : Average b C := by
  filter_upwards [u] with n t
  obtain ⟨r,q⟩ := t
  exact ⟨r,fun k ↦ le_trans (Finset.sum_le_sum (fun i _ ↦ v i)) (q k)⟩

public lemma floor (u : Average a C) (v : ∀ᶠ n in atTop, D ≤ a n) : D ≤ C := by
  by_contra! l
  obtain ⟨N,e⟩ := eventually_atTop.1 v
  obtain ⟨j,⟨B,r⟩,b⟩ := (u.and (eventually_ge_atTop N)).exists
  obtain ⟨k,t⟩ := exists_nat_gt (B/(D-C))
  have f := (div_lt_iff₀ (sub_pos.mpr l)).mp t
  have d : ∑ _i ∈ Finset.Ico j (j+k), D ≤ B+(k:ℝ)*C :=
    (Finset.sum_le_sum (fun i h ↦ e i (b.trans (Finset.mem_Ico.mp h).1))).trans (r k)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left] at d
  linarith only [f,d]

public lemma limit (u : Average a C) (t : Tendsto b atTop (𝓝 D))
    (l : ∀ᶠ n in atTop, b n ≤ a n) : D ≤ C := by
  by_contra! d
  obtain ⟨s,p,q⟩ := exists_between d
  exact p.not_ge (u.floor (((t.eventually_const_lt q).and l).mono fun _ h ↦ h.1.le.trans h.2))

end Average

end Packing

end
end MandelbrotArea.Periods.Renorm
