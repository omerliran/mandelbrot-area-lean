module

public import MandelbrotArea.SparseCenters
public import MandelbrotArea.RankAnnulus
public import MandelbrotArea.SingleReturn
public import MandelbrotArea.AreaDisks
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# The remaining comparison between small derivatives and nearby attracting components
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterPotential
noncomputable section


variable {c : ℂ} {β r δ K : ℝ} {U : ↑components}

open Renorm Renorm.Contraction
variable {θ : ℝ} {I J : Finset ℕ} {n : ℕ}

/-- At most half of any sufficiently late list can have a corresponding component
    this close, uniformly in the length of the list. -/
public lemma sparse_periods (p : 0 < θ) (k : 0 < K)
    (b : Summable (fun U : ↑components ↦ (1+reach c U)^(-θ⁻¹))) :
    ∃ n : ℕ, ∀ I : Finset ℕ, I.Nonempty → (∀ i ∈ I, n ≤ i) →
      ∃ J : Finset ℕ, J ⊆ I ∧ I.card ≤ 2*J.card ∧
        ∀ i ∈ J, ∀ U : ↑components, period U = i+1 → K*(I.card:ℝ)^θ < reach c U := by
  classical
  obtain ⟨n,t⟩ := scarce p (by positivity : 0 < K*2^θ) b
  refine ⟨n,fun I e l ↦ ?_⟩
  let A := I.filter fun i ↦ ∃ U : ↑components, period U = i+1 ∧ reach c U ≤ K*(I.card:ℝ)^θ
  have a (i) (m : i ∈ A) := (Finset.mem_filter.mp m).2
  have s : A ⊆ I := Finset.filter_subset _ _
  refine ⟨I \ A,Finset.sdiff_subset,?_,?_⟩
  · by_contra! h
    have x := Finset.card_le_card_sdiff_add_card (s:=I) (t:=A)
    have g : I.card ≤ 2*A.card := by omega
    have j := Finset.card_pos.mpr e
    have y : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,m⟩ := y
    have : Nonempty ↑components := ⟨(a i m).choose⟩
    choose! F f z using a
    have inj : Set.InjOn F (A : Set ℕ) := fun i u j d w ↦ Nat.succ.inj
      ((f i u).symm.trans ((congrArg period w).trans (f j d)))
    apply t (A.image F) ⟨_,Finset.mem_image_of_mem F m⟩
    · intro U o
      obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp o
      rw [f _ u]
      exact Nat.lt_succ_of_le (l _ (s u))
    intro U o
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp o
    rw [Finset.card_image_of_injOn inj,mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
    exact (z i u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast g) p.le) k.le)
  intro i o U d
  obtain ⟨u,h⟩ := Finset.mem_sdiff.mp o
  exact lt_of_not_ge fun w ↦ h (Finset.mem_filter.mpr ⟨u,U,d,w⟩)

end
end MandelbrotArea.Periods.CenterPotential
