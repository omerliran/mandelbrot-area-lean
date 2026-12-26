module

public import MandelbrotArea.WindowTransferLiftDefs
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Repeated square lifts for families of central paths

Start with the intermediate marks and a moving terminal path. Each
stage ends with a zero in the terminal slot. The value at time one
gives the choice of square root at time zero of the next stage.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

namespace Carry

variable {A : Type} [TopologicalSpace A] {m : ℕ} {x : A → ℂ} {γ : A → C(I,ℂ)}

/-- A continuous choice of square root cannot switch signs on a path. -/
public lemma square_constant {f : I → ℂ} (c : Continuous f) (n : ∀ t, f t ≠ 0)
    (h : ∀ s t, f s ^ 2 = f t ^ 2) (s t : I) : f s = f t := by
  let g : I → {z : ℂ // z ≠ 0} := fun u ↦ ⟨f u,n u⟩
  have b : Continuous g := c.subtype_mk _
  exact congrArg Subtype.val ((isCoveringMap_npow 2 (𝕜:=ℂ) (by norm_num)).const_of_comp b
    (fun u v ↦ Subtype.ext (h u v)) s t)

private lemma lift_family {f : I × A → ℂ} {g : A → ℂ} (c : Continuous f)
    (b : Continuous g) (n : ∀ z, f z ≠ 0) (a : ∀ u, g u ^ 2 = f (0,u)) :
    ∃ h : I × A → ℂ, Continuous h ∧ (∀ z, h z ^ 2 = f z) ∧ ∀ u, h (0,u) = g u := by
  let cov := isCoveringMap_npow 2 (𝕜:=ℂ) (by norm_num)
  have nz (u : A) : g u ≠ 0 := by
    intro e
    apply n (0,u)
    rw [← a,e]
    simp
  let F : C(I × A,{z : ℂ // z ≠ 0}) := ⟨fun z ↦ ⟨f z,n z⟩,c.subtype_mk _⟩
  let G : C(A,{z : ℂ // z ≠ 0}) := ⟨fun u ↦ ⟨g u,nz u⟩,b.subtype_mk _⟩
  have r (u : A) : F (0,u) = (⟨(G u).val ^ 2,pow_ne_zero 2 (G u).property⟩ :
      {z : ℂ // z ≠ 0}) := Subtype.ext (a u).symm
  let L := cov.liftHomotopy F G r
  exact ⟨fun z ↦ (L z).val,continuous_subtype_val.comp L.continuous,
    fun z ↦ congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts F G r) z),
    fun u ↦ congrArg Subtype.val (cov.liftHomotopy_zero F G r u)⟩

private structure Stage (m : ℕ) (x : A → ℂ) (γ : A → C(I,ℂ)) where
  f : ℕ → I × A → ℂ
  cont : ∀ i, Continuous (f i)
  apart : ∀ i j, i < j → j ≤ m → ∀ z, f i z ≠ f j z
  last : ∀ u, f m (1,u) = 0
  join : ∀ i < m, ∀ u, f i (1,u)^2 = f (i+1) (0,u) - f 0 (0,u)
  fixed : ∀ u, γ u = 0 → ∀ i ≤ m, ∀ t, f i (t,u) = critical i (x u)

private lemma first_stage (cx : Continuous x) (cg : Continuous γ)
    (v : ∀ u, Marked m (x u)) (a : ∀ u, γ u ∈ centralPaths m (x u)) :
    ∃ P : Stage m x γ, ∀ i < m, ∀ u, P.f i (1,u) = critical i (x u) := by
  let f (i : ℕ) (z : I × A) := if i = m then γ z.2 z.1 else critical i (x z.2)
  have mark (i : ℕ) (hi : i < m) (t : I) (u : A) : f i (t,u) = critical i (x u) :=
    ite_eq_right hi.ne
  have start (i : ℕ) (u : A) : f i (0,u) = critical i (x u) := by
    by_cases e : i = m
    · subst i
      simpa [f] using (a u).1
    exact ite_eq_right e
  refine ⟨⟨f,?_,?_,fun u ↦ ?_,?_,?_⟩,fun i hi u ↦ mark i hi 1 u⟩
  · intro i
    by_cases e : i = m
    · simp only [f,ite_eq_left e]
      exact continuous_eval.comp ((cg.comp continuous_snd).prodMk continuous_fst)
    · simp only [f,ite_eq_right e]
      exact (critical_entire i).continuous.comp (cx.comp continuous_snd)
  · rintro i j l h ⟨t,u⟩
    rw [mark i (l.trans_le h)]
    rcases h.lt_or_eq with k|rfl
    · rw [mark j k]
      exact (v u).2 _ _ l h
    · simpa [f] using ((a u).2.2 i l t).symm
  · simpa [f] using (a u).2.1
  · intro i hi u
    rw [mark i hi,start,start,critical,critical,id_eq,add_sub_cancel_right]
  intro u e i _ t
  rw [← start i u]
  simp [f,e]

private lemma Stage.successor (P : Stage m x γ) :
    ∃ Q : Stage m x γ, ∀ i < m, ∀ z, Q.f i z ^ 2 = P.f (i+1) z - P.f 0 z := by
  have root (i : ℕ) : ∃ h : I × A → ℂ, Continuous h ∧ (i = m → ∀ z, h z = 0) ∧
      (i < m → (∀ z, h z ^ 2 = P.f (i+1) z - P.f 0 z) ∧ ∀ u, h (0,u) = P.f i (1,u)) := by
    by_cases b : i < m
    · obtain ⟨h,c,s,l⟩ := lift_family ((P.cont (i+1)).sub (P.cont 0))
        ((P.cont i).comp (continuous_const.prodMk continuous_id'))
        (fun z ↦ sub_ne_zero.mpr (P.apart 0 (i+1) (Nat.succ_pos _) b z).symm) (P.join i b)
      exact ⟨h,c,fun e ↦ (b.ne e).elim,fun _ ↦ ⟨s,l⟩⟩
    exact ⟨fun _ ↦ 0,continuous_const,fun _ _ ↦ rfl,fun a ↦ (b a).elim⟩
  choose g c l t using root
  have nz (i : ℕ) (hi : i < m) (z : I × A) : g i z ≠ 0 := by
    intro e
    have q := (t i hi).1 z
    rw [e,zero_pow (by decide : (2:ℕ) ≠ 0)] at q
    exact P.apart 0 (i+1) (Nat.succ_pos _) hi z (sub_eq_zero.mp q.symm).symm
  have init (i : ℕ) (hi : i ≤ m) (u : A) : g i (0,u) = P.f i (1,u) := by
    rcases hi.lt_or_eq with h|rfl
    · exact (t i h).2 u
    exact (l i rfl _).trans (P.last u).symm
  refine ⟨⟨g,c,?_,fun u ↦ l m rfl _,?_,?_⟩,fun i hi ↦ (t i hi).1⟩
  · intro i j a b z e
    rcases b.lt_or_eq with h|rfl
    · have eq := congrArg (fun y : ℂ ↦ y^2) e
      simp only [(t i (a.trans h)).1 z,(t j h).1 z,sub_left_inj] at eq
      exact P.apart _ _ (Nat.succ_lt_succ a) h z eq
    exact nz i a z (e.trans (l j rfl z))
  · intro i hi u
    rw [(t i hi).1,init _ hi,init _ (Nat.zero_le _)]
  intro u e i hi y
  refine Eq.trans ?_ ((init i hi u).trans (P.fixed u e i hi 1))
  rcases hi.lt_or_eq with h|rfl
  · refine square_constant (f:=fun s ↦ g i (s,u))
      ((c i).comp (continuous_id'.prodMk continuous_const)) (fun s ↦ nz i h _) ?_ y 0
    intro s v
    rw [(t i h).1,(t i h).1,P.fixed u e _ h,P.fixed u e _ (Nat.zero_le _),
      P.fixed u e _ h,P.fixed u e _ (Nat.zero_le _)]
  exact (l i rfl _).trans (l i rfl _).symm

/-- The endpoint tuples from all iterations vary continuously with any
jointly continuous family of paths and preserve the stationary labels. -/
public theorem endpoints (cx : Continuous x) (cg : Continuous γ)
    (v : ∀ u, Marked m (x u)) (a : ∀ u, γ u ∈ centralPaths m (x u)) :
    ∃ F : ℕ → ℕ → A → ℂ, (∀ j i, Continuous (F j i)) ∧
      (∀ i < m, ∀ u, F 0 i u = critical i (x u)) ∧
      (∀ j u, F j m u = 0) ∧ (∀ j i, i < m → ∀ u, F j i u ≠ 0) ∧
      (∀ j i, i < m → ∀ u, F (j+1) i u ^ 2 = F j (i+1) u - F j 0 u) ∧
      ∀ u, γ u = 0 → ∀ j i, i ≤ m → F j i u = critical i (x u) := by
  obtain ⟨P,k⟩ := first_stage cx cg v a
  let step (Q : Stage m x γ) := Classical.choose Q.successor
  let T (j : ℕ) := step^[j] P
  refine ⟨fun j i u ↦ (T j).f i (1,u),
    fun j i ↦ ((T j).cont i).comp (continuous_const.prodMk continuous_id'),k,
    fun j ↦ (T j).last,fun j i h u ↦ ?_,?_,fun u e j i hi ↦ (T j).fixed u e i hi 1⟩
  · rw [← (T j).last u]
    exact (T j).apart i m h le_rfl _
  intro j i hi u
  have e : T (j+1) = step (T j) := iterate_succ_apply' _ _ _
  dsimp only
  rw [e]
  exact Classical.choose_spec (T j).successor i hi _

end Carry

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
