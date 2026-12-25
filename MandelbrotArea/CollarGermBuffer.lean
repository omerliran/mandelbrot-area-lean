module

public import MandelbrotArea.CenterDiskReturn
public import MandelbrotArea.HybridUniqueUnique
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the exact filled set on a compact buffer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Collar
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {J L : ι → Set ℂ}

/-- A single compact isolating neighborhood. The map only needs to vary
continuously along the base fiber over its closure. -/
public structure Buffer (F : ι → ℂ → ℂ) (s : ι) (U : Set ℂ) : Prop where
  compact : IsCompact (closure U)
  joint : ∀ x ∈ closure U, ContinuousAt (uncurry F) (s,x)
  inside : ∀ x ∈ closure U, F s x ∈ closure U → x ∈ U

public lemma Buffer.limit (d : Buffer F s U)
    (h : ∃ᶠ p : ι × ℂ in 𝓝 (s,x), p.2 ∈ filled (F p.1) U) :
    x ∈ filled (F s) U := by
  have u (n : ℕ) : ContinuousAt (fun p : ι × ℂ ↦ (F p.1)^[n] p.2) (s,x) ∧
      (F s)^[n] x ∈ closure U := by
    induction n with
    | zero =>
      refine ⟨continuousAt_snd,mem_closure_iff_frequently.mpr ?_⟩
      exact (continuousAt_snd (p:=(s,x))).tendsto.frequently (h.mono fun _ i ↦ i 0)
    | succ n ih =>
      have b : ContinuousAt (fun p : ι × ℂ ↦ (F p.1)^[n+1] p.2) (s,x) := by
        simp only [iterate_succ_apply']
        exact (d.joint _ ih.2).comp (f:=fun p : ι × ℂ ↦ (p.1,(F p.1)^[n] p.2))
          (continuousAt_fst.prodMk ih.1)
      refine ⟨b,mem_closure_iff_frequently.mpr ?_⟩
      exact b.tendsto.frequently (h.mono fun _ i ↦ i (n+1))
  intro n
  exact d.inside _ (u n).2 (by rw [← iterate_succ_apply' (F s) n x];exact (u (n+1)).2)

public theorem Buffer.upper (d : Buffer F s U) {P : ι → ℂ → Prop}
    (h : ∀ x ∈ filled (F s) U, ∀ᶠ p : ι × ℂ in 𝓝 (s,x), P p.1 p.2) :
    ∀ᶠ t in 𝓝 s, ∀ x ∈ filled (F t) U, P t x := by
  suffices ∀ᶠ t in 𝓝 s, ∀ x ∈ closure U, x ∈ filled (F t) U → P t x from
    this.mono fun _ i x k ↦ i x (subset_closure (k 0)) k
  apply DiskIndex.tube d.compact
  intro x _
  by_cases l : ∃ᶠ p : ι × ℂ in 𝓝 (s,x), p.2 ∈ filled (F p.1) U
  · exact (h x (d.limit l)).mono fun _ a _ ↦ a
  exact (not_frequently.mp l).mono fun _ a b ↦ (a b).elim

public lemma Buffer.restrict (d : Buffer F s U)
    (h : ∀ x ∈ filled (F s) U, ∀ᶠ p : ι × ℂ in 𝓝 (s,x),
      p.2 ∈ J p.1 ∧ F p.1 p.2 = G p.1 p.2) :
    ∀ᶠ t in 𝓝 s, filled (F t) U ⊆ filled (G t) (J t) ∧
      ∃ D : Set ℂ, IsOpen D ∧ filled (F t) U ⊆ D ∧ EqOn (F t) (G t) D := by
  let W := {p : ι × ℂ | p.2 ∈ J p.1 ∧ F p.1 p.2 = G p.1 p.2}
  have l := d.upper (P:=fun t x ↦ (t,x) ∈ interior W)
    (fun x i ↦ isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr (h x i)))
  filter_upwards [l] with t a
  have b (z) (i : z ∈ filled (F t) U) : z ∈ J t ∧ F t z = G t z :=
    show (t,z) ∈ W from interior_subset (a z i)
  refine ⟨?_,(fun z ↦ (t,z)) ⁻¹' interior W,isOpen_interior.preimage
    (continuous_const.prodMk continuous_id),fun x i ↦ a x i,?_⟩
  · intro z i n
    have e (k : ℕ) : (G t)^[k] z = (F t)^[k] z := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply' (G t),iterate_succ_apply' (F t),ih,(b _ (repeat_filled i k)).2]
    rw [e]
    exact (b _ (repeat_filled i n)).1
  intro x i
  exact (show (t,x) ∈ W from interior_subset i).2

end Collar
end
end MandelbrotArea.Periods.Parapuzzle
