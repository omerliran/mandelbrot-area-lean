module

public import MandelbrotArea.SurgeryLocalDisk
public import MandelbrotArea.PostcriticalPartition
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
# Uniform separation of distinct labels in a fixed renormalization tower
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

public theorem separation (u : InfiniteReturns c) (a : Level c q U W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, dist (point c 0 i) (point c 0 j) < δ → i%q = j%q := by
  let K := fun i ↦ orbitSet c ∩ tile c q U i
  have k (i) (v : i < q) : IsCompact (K i) := ((partition u a).1 i v).1
  have m : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i < q, ∀ j < q,
      ∀ x ∈ K i, ∀ y ∈ K j, dist x y < δ → i = j := by
    refine (eventually_all_finite (finite_Iio q)).mpr fun i hi ↦ ?_
    refine (eventually_all_finite (finite_Iio q)).mpr fun j hj ↦ ?_
    by_cases e : i = j
    · exact Eventually.of_forall (fun _ _ _ _ _ _ ↦ e)
    have p : K j ⊆ (K i)ᶜ := fun x v y ↦ e
      ((label u a v.1).unique ⟨hi,y.2⟩ ⟨hj,v.2⟩)
    obtain ⟨ε,l,t⟩ := (k j hj).exists_thickening_subset_open
      (k i hi).isClosed.isOpen_compl p
    filter_upwards [(show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l))] with δ r x v y w d
    exact (t (mem_thickening_iff.mpr ⟨y,w,d.trans r⟩) v).elim
  obtain ⟨δ,l,d⟩ := (m.and (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin)).exists
  exact ⟨δ,d,fun i j ↦ l _ (Nat.mod_lt i a.pos) _ (Nat.mod_lt j a.pos)
    _ ⟨subset_closure ⟨i,rfl⟩,a.visit i⟩ _ ⟨subset_closure ⟨j,rfl⟩,a.visit j⟩⟩

@[expose] public def tracks (c x : ℂ) (n : ℕ) (δ : ℝ) :=
  ∀ j ≤ n+1, dist (point x 0 j) (point c 0 j) < δ

public lemma tracks.refl (c : ℂ) (n : ℕ) (p : 0 < δ) : tracks c c n δ :=
  fun j _ ↦ by simpa only [dist_self] using p

public lemma tracks.mono (h : tracks c x n δ) (l : δ ≤ ε) : tracks c x n ε :=
  fun j v ↦ (h j v).trans_le l

public lemma tracks.of_phases (p : 0 < δ)
    (h : ∀ i ≤ n, dist (critical i x) (critical i c) < δ) : tracks c x n δ := by
  intro i l
  cases i with
  | zero => simpa only [point,iterate_zero_apply,dist_self] using p
  | succ i => rw [point,point,zero_start,zero_start]; exact h _ (by omega)

end Tower

end
end MandelbrotArea.Periods.Surgery
