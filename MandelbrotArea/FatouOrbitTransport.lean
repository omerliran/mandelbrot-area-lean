module

public import MandelbrotArea.FatouOrbitUnivalent
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Consistent transport of a coefficient on a wandering component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

/-- Equal forward images of points of a common component force both
the times and the starting points to agree. -/
private lemma unique_meeting (a : c ∈ M) (u : Repelling c) (o : IsOpen U)
    (b : IsPreconnected U) (r : U ⊆ interior (body c))
    (p : x ∈ U) (v : y ∈ U) (e : point c x i = point c y j) :
    i = j ∧ x = y := by
  have l (x y : ℂ) (i j : ℕ) (p : x ∈ U) (v : y ∈ U)
      (e : point c x i = point c y j) : i ≤ j := by
    by_contra! t
    apply no_periodic a u (interior_forward (r p) j) (Nat.sub_pos_of_lt t)
    have w := (b.image _ (cont_point c j).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ p) (show (quad c)^[j] '' U ⊆ interior (body c) from
        image_subset_iff.mpr fun _ h ↦ interior_forward (r h) j)
    apply w
    refine ⟨y,v,?_⟩
    unfold point at *
    rw [← iterate_add_apply,Nat.sub_add_cancel t.le]
    exact e.symm
  obtain rfl := le_antisymm (l _ _ _ _ p v e) (l _ _ _ _ v p e.symm)
  exact ⟨rfl,component_inj a u o b r i p v e⟩

private lemma pull_iter (a : c ∈ M) (m : point c x i ∈ interior (body c)) :
    x ∈ interior (body c) := by
  induction i with
  | zero => exact m
  | succ i ih => exact ih (interior_pull a ((point_step c x i) ▸ m))

private def spin (c x : ℂ) (n : ℕ) := mulAt c x n / conj (mulAt c x n)

private lemma spin_zero (c x : ℂ) : spin c x 0 = 1 := by simp [spin,mulAt,orbit]

private lemma spin_one (c x : ℂ) : spin c x 1 = x / conj x := by
  have w : conj (2:ℂ) = 2 := by
    rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [spin,mulAt,orbit,w]
  ring

private lemma spin_add (c x : ℂ) (i j : ℕ) :
    spin c x (i+j) = spin c (point c x j) i * spin c x j := by
  simp only [spin,NeutralCycle.weight_add,map_mul]
  ring

private lemma regular_weight (a : c ∈ M) (u : Repelling c) (p : x ∈ interior (body c))
    (i : ℕ) : mulAt c x i ≠ 0 :=
  norm_pos_iff.mp (Expansion.positive (fun i ↦ no_zero a u (interior_forward p i)) i)

private lemma spin_norm (a : c ∈ M) (u : Repelling c) (p : x ∈ interior (body c))
    (i : ℕ) : ‖spin c x i‖ = 1 := by
  rw [spin,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (regular_weight a u p i))]

private lemma spin_ne (a : c ∈ M) (u : Repelling c) (p : x ∈ interior (body c))
    (i : ℕ) : spin c x i ≠ 0 := norm_pos_iff.mp ((spin_norm a u p i).symm ▸ one_pos)

private lemma spin_cts (a : c ∈ M) (u : Repelling c) (p : x ∈ interior (body c))
    (i : ℕ) : ContinuousAt (fun z ↦ spin c z i) x := by
  have t : Continuous (fun z ↦ mulAt c z i) :=
    (weight_continuous i).comp (continuous_const.prodMk continuous_id')
  exact t.continuousAt.div (Complex.continuous_conj.comp t).continuousAt
    (by
      change conj (mulAt c x i) ≠ 0
      simpa using regular_weight a u p i)

private def reaches (c : ℂ) (S : Set ℂ) (x : ℂ) :=
  ∃ i j : ℕ, ∃ y ∈ S, point c x i = point c y j

private def matchesAt (c : ℂ) (S : Set ℂ) (x z : ℂ) :=
  ∃ i j : ℕ, ∃ y ∈ S, point c x i = point c y j ∧ z * spin c x i = spin c y j

private lemma reaches_mem (a : c ∈ M) (r : S ⊆ interior (body c))
    (h : reaches c S x) : x ∈ interior (body c) := by
  obtain ⟨i,j,y,l,e⟩ := h
  exact pull_iter (i:=i) a (e.symm ▸ interior_forward (r l) j)

private lemma reaches_step (c : ℂ) (S : Set ℂ) (x : ℂ) :
    reaches c S (quad c x) ↔ reaches c S x := by
  constructor
  · rintro ⟨i,j,y,v,e⟩
    exact ⟨i+1,j,y,v,by rw [point,iterate_succ_apply]; exact e⟩
  rintro ⟨i,j,y,v,e⟩
  refine ⟨i,j+1,y,v,?_⟩
  rw [point_step,← e,point,← iterate_succ_apply,iterate_succ_apply']
  rfl

private lemma matches_later (m : point c x i = point c y j)
    (h : z * spin c x i = spin c y j) (k : ℕ) :
    point c x (k+i) = point c y (k+j) ∧ z * spin c x (k+i) = spin c y (k+j) := by
  constructor
  · simp only [point,iterate_add_apply]
    exact congrArg ((quad c)^[k]) m
  rw [spin_add,spin_add,m,mul_left_comm,h]

private lemma compatible (a : c ∈ M) (u : Repelling c) (o : IsOpen U)
    (b : IsPreconnected U) (r : U ⊆ interior (body c)) (s : S ⊆ U)
    (h : matchesAt c S x z) (l : matchesAt c S x y) : z = y := by
  obtain ⟨i,j,p,v,e,f⟩ := h
  obtain ⟨k,m,q,w,d,g⟩ := l
  obtain ⟨e₁,f₁⟩ := matches_later e f k
  obtain ⟨e₂,f₂⟩ := matches_later d g i
  rw [Nat.add_comm k i] at e₁ f₁
  obtain ⟨m₀,rfl⟩ := unique_meeting a u o b r (s v) (s w) (e₁.symm.trans e₂)
  rw [m₀] at f₁
  have t := reaches_mem a (s.trans r) (show reaches c S x from ⟨i,j,p,v,e⟩)
  exact mul_right_cancel₀ (spin_ne a u t _) (f₁.trans f₂.symm)

/-- Invariant coefficient supported in the bounded-orbit interior. -/
public structure Invariant (c : ℂ) (f : ℂ → ℂ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  measurable : Measurable f
  bound : ∀ x, ‖f x‖ ≤ B
  outside : ∀ x, x ∉ interior (body c) → f x = 0
  step : ∀ x, f (quad c x) = f x * (x / conj x)

/-- Extend the indicator of any open subset by the invariant law. The
extension is continuous on the open set of points whose orbits meet a
forward image. Off this set it is zero. -/
public theorem transport (a : c ∈ M) (u : Repelling c) (o : IsOpen U)
    (b : IsPreconnected U) (r : U ⊆ interior (body c)) (s : S ⊆ U) (t : IsOpen S) :
    ∃ f, Invariant c f 1 ∧ EqOn f (S.indicator (fun _ ↦ 1)) U := by
  have v := s.trans r
  have choose_value (x : ℂ) : ∃ z, (reaches c S x → matchesAt c S x z) ∧
      (¬reaches c S x → z = 0) := by
    by_cases h : reaches c S x
    · have p := reaches_mem a v h
      obtain ⟨i,j,y,l,e⟩ := h
      exact ⟨spin c y j / spin c x i,fun _ ↦
        ⟨i,j,y,l,e,div_mul_cancel₀ _ (spin_ne a u p i)⟩,fun h ↦ (h ⟨i,j,y,l,e⟩).elim⟩
    exact ⟨0,fun l ↦ (h l).elim,fun _ ↦ rfl⟩
  choose f P Q using choose_value
  have formula (x i j y) (l : y ∈ S) (e : point c x i = point c y j) :
      f x = spin c y j / spin c x i := by
    have h : reaches c S x := ⟨i,j,y,l,e⟩
    exact compatible a u o b r s (P _ h)
      ⟨i,j,y,l,e,div_mul_cancel₀ _ (spin_ne a u (reaches_mem a v h) i)⟩
  let T := {x | reaches c S x}
  have opened : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨i,j,y,l,e⟩
    have h : (quad c)^[j] '' S ∈ 𝓝 ((quad c)^[i] x) :=
      (iterate_open c j _ t).mem_nhds ⟨y,l,e.symm⟩
    filter_upwards [((entire c i).continuous.tendsto x) h] with z m
    obtain ⟨w,d,g⟩ := m
    exact ⟨i,j,w,d,g.symm⟩
  have cont : ContinuousOn f T := by
    intro x h
    have p := reaches_mem a v h
    obtain ⟨i,j,y,l,e⟩ := h
    let F := fun w : ℂ × ℂ ↦ spin c w.2 j / spin c w.1 i
    have d₁ : ContinuousAt (fun w : ℂ × ℂ ↦ spin c w.1 i) (x,y) :=
      (spin_cts a u p i).comp (f:=Prod.fst) (x:=(x,y)) continuousAt_fst
    have d₂ : ContinuousAt (fun w : ℂ × ℂ ↦ spin c w.2 j) (x,y) :=
      (spin_cts a u (v l) j).comp (f:=Prod.snd) (x:=(x,y)) continuousAt_snd
    have d : ContinuousAt F (x,y) := d₂.div d₁ (spin_ne a u p i)
    apply ContinuousAt.continuousWithinAt
    intro W hW
    rw [formula _ _ _ _ l e] at hW
    obtain ⟨A,m,B,n,k⟩ := mem_nhds_prod_iff.mp (d hW)
    have g := (iterate_open c j).image_mem_nhds (inter_mem (t.mem_nhds l) n)
    rw [show (quad c)^[j] y = (quad c)^[i] x from e.symm] at g
    change f ⁻¹' W ∈ 𝓝 x
    filter_upwards [m,((entire c i).continuous.tendsto x) g] with z zA zB
    obtain ⟨w,⟨w₁,w₂⟩,w₃⟩ := zB
    change f z ∈ W
    rw [formula z i j w w₁ w₃.symm]
    exact k (show (z,w) ∈ A ×ˢ B from ⟨zA,w₂⟩)
  have meas : Measurable f := by
    apply measurable_of_restrict_of_restrict_compl opened.measurableSet
    · exact (continuousOn_iff_continuous_domRestrict.mp cont).measurable
    rw [show Tᶜ.domRestrict f = (fun _ ↦ (0:ℂ)) from funext fun z ↦ Q _ z.2]
    exact measurable_const
  refine ⟨f,⟨zero_le_one,meas,?_,?_,?_⟩,?_⟩
  · intro x
    by_cases h : reaches c S x
    · have p := reaches_mem a v h
      obtain ⟨i,j,y,l,e⟩ := h
      rw [formula _ _ _ _ l e,norm_div,spin_norm a u p,spin_norm a u (v l),div_one]
    rw [Q _ h,norm_zero]
    exact zero_le_one
  · exact fun x n ↦ Q _ (fun h ↦ n (reaches_mem a v h))
  · intro x
    by_cases h : reaches c S (quad c x)
    · obtain ⟨i,j,y,l,e,f₀⟩ := P _ h
      apply compatible a u o b r s (P _ h)
      refine ⟨i,j,y,l,e,?_⟩
      rw [← spin_one,mul_assoc,mul_comm (spin c x 1)]
      have k₀ : point c x (i+1) = point c y j := by rw [point,iterate_succ_apply]; exact e
      have j₀ := formula x _ _ _ l k₀
      have h₀ := reaches_mem a v ((reaches_step c S x).mp h)
      have g := (eq_div_iff (spin_ne a u h₀ (i+1))).mp j₀
      rw [spin_add] at g
      exact g
    rw [Q _ h,Q _ (mt (reaches_step c S x).mpr h),zero_mul]
  · intro x p
    by_cases l : x ∈ S
    · rw [indicator_of_mem l,formula x 0 0 x l rfl,spin_zero,div_one]
    rw [indicator_of_notMem l]
    apply Q
    rintro ⟨i,j,y,g,e⟩
    exact l ((unique_meeting a u o b r p (s g) e).2.symm ▸ g)

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
