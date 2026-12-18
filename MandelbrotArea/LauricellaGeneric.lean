module

public import MandelbrotArea.LauricellaSpecialize
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A common regular equation from pointwise algebraicity on the circle
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Polynomial
variable {T : Plane}

open Metric

@[expose] public def unit : Set ℂ := sphere 0 1

public lemma unit_connected : IsPreconnected unit :=
  isPreconnected_sphere (by rw [Complex.rank_real_complex];norm_num) _ _

public lemma uncountable_unit : ¬ unit.Countable := by
  intro h
  have g := unit_connected.intermediate_value (a:=-1) (b:=1)
    (by simp [unit]) (by simp [unit]) Complex.continuous_re.continuousOn
  have q := Cardinal.Real.Icc_countable_iff.mp ((h.image _).mono g)
  norm_num at q

@[expose] public def exceptional (f : ℂ → ℂ) :=
  ⋃ T : Plane, {x | plane T x (f x) = 0 ∧ ∀ᶠ z in 𝓝[≠] x, plane T z (f z) ≠ 0}

public lemma exceptional_countable (f : ℂ → ℂ) : (exceptional f).Countable := by
  have : Countable (Polynomial ℚ) := Polynomial.toFinsupp_injective.countable
  have : Countable Plane := Polynomial.toFinsupp_injective.countable
  apply Set.countable_iUnion
  intro T
  refine IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_iff_nhdsNE.mpr ?_)
  intro x h
  rw [inf_principal_eq_bot]
  filter_upwards [h.2] with y q
  exact fun p ↦ q p.1

public lemma lift_plane (p : IsAlgebraic (Base x) (f x)) (q : AnalyticAt ℂ f x)
    (r : x ∉ exceptional f) :
    ∃ T : Plane, (∀ᶠ z in 𝓝 x, plane T z (f z) = 0) ∧ plane (derivative T) x (f x) ≠ 0 := by
  obtain ⟨T,u,v⟩ := simple_plane p
  refine ⟨T,?_,v⟩
  rcases (plane_analytic T q).eventually_eq_zero_or_eventually_ne_zero with a|a
  · exact a
  · exact False.elim (r (mem_iUnion.mpr ⟨T,u,a⟩))

@[expose] public def reflect (f : ℂ → ℂ) (w : ℂ) := conj (f (conj w⁻¹))

@[expose] public def integrand (f : ℂ → ℂ) (w : ℂ) := deriv f w * reflect f w

public lemma pick_plane (p : AnalyticOnNhd ℂ f unit)
    (q : AnalyticOnNhd ℂ (integrand f) unit)
    (a : ∀ x ∈ unit, IsAlgebraic (Base x) (f x))
    (b : ∀ x ∈ unit, IsAlgebraic (Base x) (reflect f x)) :
    ∃ x ∈ unit, ∃ T : Plane, (∀ᶠ z in 𝓝 x, plane T z (integrand f z) = 0) ∧
      plane (derivative T) x (integrand f x) ≠ 0 := by
  obtain ⟨x,e,g⟩ := Set.not_subset.mp (show ¬unit ⊆ exceptional f ∪ exceptional (integrand f)
    from fun h ↦ uncountable_unit (((exceptional_countable _).union
      (exceptional_countable _)).mono h))
  obtain ⟨T,u,v⟩ := lift_plane (a x e) (p x e) (fun t ↦ g (Or.inl t))
  have s := (plane_slope u v (p x e).differentiableAt).mul (b x e)
  exact ⟨x,e,lift_plane s (q x e) (fun t ↦ g (Or.inr t))⟩

end
end MandelbrotArea.Lauricella
