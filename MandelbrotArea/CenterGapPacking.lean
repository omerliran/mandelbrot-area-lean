module

public import MandelbrotArea.ContactCapacity
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite packing at different scales

Select representatives of center and mark pairs in order of decreasing scale.
Each mark survives at most once. For each center the witnesses give distinct
representatives, with at most one above the scale cutoff. Counting these
incidences uses finitely many halvings from each representative's own scale.
-/

open Set Metric
open scoped Classical

namespace MandelbrotArea.Periods.CenterGap
noncomputable section

open Renorm.Visits.Punctures.Contacts

/-- Keep a pair unless a surviving pair at least as large already covers it.
Strict coverage lets the original marks attain their separation threshold. -/
private lemma representatives {ι : Type} (A : Finset ι) (s : ι → ℝ) (p : ι → ℂ)
    {a : ℝ} (ha : 0 < a) (pos : ∀ i ∈ A, 0 < s i) :
    ∃ J ⊆ A, (∀ i ∈ A, ∃ j ∈ J, s i ≤ s j ∧ dist (p i) (p j) < a*s i) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → min (a*s i) (a*s j) ≤ dist (p i) (p j) := by
  induction A using Finset.induction_on_min_value s with
  | empty => exact ⟨∅,by simp⟩
  | insert i A _ small ih =>
    obtain ⟨J,sub,cover,sep⟩ := ih (fun j h ↦ pos j (Finset.mem_insert_of_mem h))
    by_cases close : ∃ j ∈ J, dist (p i) (p j) < a*s i
    · obtain ⟨j,h,d⟩ := close
      refine ⟨J,sub.trans (Finset.subset_insert _ _),?_,sep⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|k
      · exact ⟨j,h,small _ (sub h),d⟩
      · exact cover _ k
    have far (j) (h : j ∈ J) : a*s i ≤ dist (p i) (p j) :=
      not_lt.mp (fun d ↦ close ⟨j,h,d⟩)
    refine ⟨insert i J,Finset.insert_subset_insert i sub,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|k
      · exact ⟨_,Finset.mem_insert_self _ _,le_rfl,by
          rw [dist_self]
          exact mul_pos ha (pos _ hu)⟩
      obtain ⟨j,h,b,d⟩ := cover _ k
      exact ⟨j,Finset.mem_insert_of_mem h,b,d⟩
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with rfl|h <;>
      rcases Finset.mem_insert.mp hv with rfl|k
    · exact (ne rfl).elim
    · exact (min_le_left _ _).trans (far _ k)
    · rw [dist_comm]
      exact (min_le_right _ _).trans (far _ h)
    · exact sep _ h _ k ne

variable {ι : Type} {M C n : ℕ} {a R K : ℝ} {X : Finset ι} {B : Finset ℂ}
  {b : ι → ℂ} {r : ι → ℝ}

/-- A fixed representative at scale R can be charged at most C times
in each of n half-open bands. -/
private lemma count_bands (pos : 0 ≤ K) (cap : Capacity (2*(K+1)) (1/8) C)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x/8 ≤ dist (b x) (b y))
    (z : ℂ) (hr : 0 < R) (S : Finset ι) (sub : S ⊆ X)
    (h : ∀ x ∈ S, dist z (b x) < (K+1)*r x ∧ r x ≤ R ∧ R < 2^n*r x) :
    S.card ≤ n*C := by
  induction n generalizing S R with
  | zero =>
    have e : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x u ↦ ?_
      obtain ⟨_,l,g⟩ := h x u
      exact l.not_gt (by simpa using g)
    simp [e]
  | succ n ih =>
    let P := fun x ↦ R/2 < r x
    have upper : (S.filter P).card ≤ C := by
      rw [← Fintype.card_coe]
      apply cap (fun x : ↥(S.filter P) ↦ b x.val) (a:=z) (half_pos hr)
      · intro x
        obtain ⟨u,_⟩ := Finset.mem_filter.mp x.property
        obtain ⟨d,l,_⟩ := h _ u
        rw [dist_comm]
        linarith only [d,l,mul_le_mul_of_nonneg_left l pos]
      intro x y ne
      obtain ⟨u,lo⟩ := Finset.mem_filter.mp x.property
      have d := sep _ (sub u) _ (sub (Finset.mem_filter.mp y.property).1)
        (fun e ↦ ne (Subtype.ext e))
      change R/2 < r x.val at lo
      linarith only [d,lo]
    have lower : (S.filter fun x ↦ ¬ P x).card ≤ n*C := by
      refine ih (half_pos hr) _ ((Finset.filter_subset _ _).trans sub) ?_
      intro x hx
      obtain ⟨u,b⟩ := Finset.mem_filter.mp hx
      obtain ⟨d,_,g⟩ := h _ u
      rw [pow_succ] at g
      exact ⟨d,not_lt.mp b,by linarith only [g]⟩
    rw [← Finset.card_filter_add_card_filter_not (s:=S) P,Nat.succ_mul]
    exact (Nat.add_le_add upper lower).trans_eq (Nat.add_comm _ _)

private def incident (b : ι → ℂ) (r : ι → ℝ) (K : ℝ) (n : ℕ) (x : ι)
    (y : ι × ℂ) : Prop :=
  dist y.2 (b x) < (K+1)*r x ∧ r x ≤ r y.1 ∧ r y.1 < 2^n*r x

/-- All M witnesses give distinct nearby representatives. Two representatives
above the scale cutoff would be too far apart to lie in the same disk. -/
private lemma count_marks (J : Finset (ι × ℂ)) (x : ι)
    (pos : 0 < r x) (ha : 0 < a) (small : a ≤ 1) (wide : 2*(K+1) ≤ a*2^n)
    (cover : ∀ t ∈ B, ∃ y ∈ J, r x ≤ r y.1 ∧ dist t y.2 < a*r x)
    (sep : ∀ y ∈ J, ∀ z ∈ J, y ≠ z → min (a*r y.1) (a*r z.1) ≤ dist y.2 z.2)
    (t : Fin M → ℂ) (mem : ∀ i, t i ∈ B) (near : ∀ i, dist (t i) (b x) ≤ K*r x)
    (apart : ∀ i j, i ≠ j → 2*a*r x ≤ dist (t i) (t j)) :
    M-1 ≤ (J.bipartiteAbove (incident b r K n) x).card := by
  let S := J.filter fun y ↦ dist y.2 (b x) < (K+1)*r x ∧ r x ≤ r y.1
  have many : M ≤ S.card := by
    choose f jf bf df using fun i ↦ cover (t i) (mem i)
    have fits (i) : f i ∈ S := by
      refine Finset.mem_filter.mpr ⟨jf i,?_,bf i⟩
      apply (dist_triangle_left _ _ (t i)).trans_lt
      linarith only [df i,near i,mul_le_mul_of_nonneg_right small pos.le]
    let g := fun i ↦ (⟨f i,fits i⟩ : ↥S)
    have inj : Function.Injective g := by
      intro i j eq
      by_contra ne
      have e : f i = f j := congrArg Subtype.val eq
      have d := df i
      rw [e] at d
      linarith only [apart i j ne,dist_triangle_right (t i) (t j) (f j).2,d,df j]
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g inj
  let P := fun y : ι × ℂ ↦ r y.1 < 2^n*r x
  have few : (S.filter fun y ↦ ¬ P y).card ≤ 1 := by
    have large (y) (hy : ¬ P y) : 2*(K+1)*r x ≤ a*r y.1 := by
      apply (mul_le_mul_of_nonneg_right wide pos.le).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (not_lt.mp hy) ha.le
    apply Finset.card_le_one.mpr
    intro y hy z hz
    by_contra ne
    obtain ⟨u,w⟩ := Finset.mem_filter.mp hy
    obtain ⟨v,c⟩ := Finset.mem_filter.mp hz
    obtain ⟨i,d,_⟩ := Finset.mem_filter.mp u
    obtain ⟨j,e,_⟩ := Finset.mem_filter.mp v
    have bound := (le_min (large y w) (large z c)).trans (sep y i z j ne)
    linarith only [bound,d,e,dist_triangle_right y.2 z.2 (b x)]
  have sub : S.filter P ⊆ J.bipartiteAbove (incident b r K n) x := by
    intro y hy
    obtain ⟨u,b⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,d,e⟩ := Finset.mem_filter.mp u
    exact (Finset.mem_bipartiteAbove _).mpr ⟨i,d,e,b⟩
  have split := Finset.card_filter_add_card_filter_not (s:=S) P
  exact le_trans (by omega) (Finset.card_le_card sub)

/-- An indexed family with at most two marks per center on average cannot
have arbitrarily many separated marks in every fixed multiple of its disks. -/
public theorem packing_family {ι : Type} {η K : ℝ} (ep : 0 < η) (es : η ≤ 1) (kp : 0 ≤ K) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (X : Finset ι) (B : Finset ℂ) (b : ι → ℂ) (r : ι → ℝ),
      X.Nonempty → B.card ≤ 2*X.card → (∀ x ∈ X, 0 < r x) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x/8 ≤ dist (b x) (b y)) →
      (∀ x ∈ X, ∃ t : Fin M → ℂ, (∀ i, t i ∈ B) ∧ (∀ i, dist (t i) (b x) ≤ K*r x) ∧
        ∀ i j, i ≠ j → (η/(10*(M:ℝ)))*r x ≤ dist (t i) (t j)) → False := by
  obtain ⟨C,cap⟩ := capacity (2*(K+1)) (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨d,g⟩ := pow_unbounded_of_one_lt (40*(K+1)/η) (show (1:ℝ) < 2 by norm_num)
  -- The extra d halvings cover the ratio of the disk size to the mark spacing.
  let k := 2*C+d+1
  let M : ℕ := 2^(2*k)
  let n := 2*k+d
  have growth : 2*(n*C)+1 < M := by
    apply lt_of_lt_of_le _ (Nat.two_mul_sq_add_one_le_two_pow_two_mul k)
    dsimp [n,k]
    nlinarith
  have two : 2 ≤ M := by omega
  have big : 2*(n*C) < M-1 := by omega
  let a := η/(10*(M:ℝ))/2
  have m : (2:ℝ) ≤ M := by exact_mod_cast two
  have ha : 0 < a := by unfold a; positivity
  have small : a ≤ 1 := by
    unfold a
    field_simp
    linarith only [m,es]
  have wide : 2*(K+1) ≤ a*2^n := by
    have e : (2:ℝ)^n = M*(2:ℝ)^d := by simp only [M,n,pow_add,Nat.cast_pow,Nat.cast_ofNat]
    rw [e]
    unfold a
    field_simp
    linarith only [(div_lt_iff₀ ep).mp g]
  refine ⟨M,two,?_⟩
  intro X B b r nonempty card pos sep marks
  obtain ⟨J,sub,cover,apart⟩ := representatives (X ×ˢ B) (fun y ↦ r y.1) Prod.snd ha
    (fun y h ↦ pos _ (Finset.mem_product.mp h).1)
  have size : J.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun _ h ↦ (Finset.mem_product.mp (sub h)).2) ?_
    intro y u z v e
    by_contra ne
    have d := apart _ u _ v ne
    rw [e,dist_self] at d
    exact d.not_gt (lt_min (mul_pos ha (pos _ (Finset.mem_product.mp (sub u)).1))
      (mul_pos ha (pos _ (Finset.mem_product.mp (sub v)).1)))
  have counted : X.card*(M-1) ≤ J.card*(n*C) := by
    apply Finset.card_mul_le_card_mul (incident b r K n)
    · intro x hx
      obtain ⟨t,mem,near,far⟩ := marks x hx
      refine count_marks (b:=b) J x (pos _ hx) ha small wide
        (fun z hz ↦ cover (x,z) (Finset.mem_product.mpr ⟨hx,hz⟩)) apart t mem near ?_
      intro i j ne
      rw [show 2*a = η/(10*(M:ℝ)) by unfold a; ring]
      exact far i j ne
    intro y hy
    refine count_bands kp cap sep y.2 (pos _ (Finset.mem_product.mp (sub hy)).1) _
      (Finset.filter_subset _ _) ?_
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  exact (Nat.mul_lt_mul_of_pos_left big (Finset.card_pos.mpr nonempty)).not_ge
    (counted.trans ((Nat.mul_le_mul_right _ (size.trans card)).trans_eq (by ring)))

/-- When the marks are no more numerous than the centers, some center
has fewer than M separated marks in its doubled disk. -/
public theorem packing :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (X B : Finset ℂ) (r : ℂ → ℝ), X.Nonempty → B.card ≤ X.card →
      (∀ x ∈ X, 0 < r x) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → r x/8 ≤ dist x y) →
      (∀ x ∈ X, ∃ t : Fin M → ℂ, (∀ i, t i ∈ B) ∧ (∀ i, dist (t i) x < 2*r x) ∧
        ∀ i j, i ≠ j → (1/(100*(M:ℝ)))*r x ≤ dist (t i) (t j)) → False := by
  obtain ⟨M,two,pack⟩ := packing_family (ι:=ℂ) (η:=1/10) (K:=2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M,two,?_⟩
  intro X B r ne card pos sep marks
  apply pack X B id r ne (by omega) pos sep
  intro x hx
  obtain ⟨t,mem,near,apart⟩ := marks x hx
  refine ⟨t,mem,fun i ↦ (near i).le,?_⟩
  rw [show (1:ℝ)/10/(10*M) = 1/(100*M) by rw [div_div]; congr 1; ring]
  exact apart

end
end MandelbrotArea.Periods.CenterGap
