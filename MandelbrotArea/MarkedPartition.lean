module

public import MandelbrotArea.SignedArcs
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite cuts away from the arms

A continuous curve can visit the same closed set infinitely often.
For finitely many disjoint closed obstacles it still admits a finite
subdivision outside them with each part meeting at most one obstacle.
Only the connectedness of the parameter intervals is used.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {T : ι → Set ℝ} {W W' J L : Set ℝ} {t u v : ℝ}

@[expose] public def Gap (T : ι → Set ℝ) (t : ℝ) := ∀ i, t ∉ T i
@[expose] public def Only (T : ι → Set ℝ) (i : ι) (L : Set ℝ) :=
  ∀ j, j ≠ i → ∀ z ∈ L, z ∉ T j

public inductive Split (T : ι → Set ℝ) : ℝ → ℝ → Set ℝ → Prop
  | one {L : Set ℝ} {x y : ℝ} {i : ι} : IsPreconnected L → x ∈ L → y ∈ L → Only T i L →
    Split T x y {x,y}
  | join {x y z : ℝ} {A B : Set ℝ} : Split T x y A → Split T y z B → Gap T y →
    Split T x z (A ∪ B)

public lemma Split.ends (s : Split T t u W) : t ∈ W ∧ u ∈ W ∧ W.Finite := by
  induction s with
  | one => simp
  | join _ _ _ a b => exact ⟨.inl a.1,.inr b.2.1,a.2.2.union b.2.2⟩

public lemma Split.gaps (s : Split T t u W) (h : Gap T t) (k : Gap T u) :
    ∀ z ∈ W, Gap T z := by
  induction s with
  | one =>
    rintro _ (rfl|rfl)
    · exact h
    exact k
  | join _ _ g a b => exact fun z v ↦ v.elim (a h g z) (b g k z)

public lemma Split.append (s : Split T t u W) {i : ι} (c : IsPreconnected L)
    (h : u ∈ L) (j : v ∈ L) (m : Only T i L) : ∃ D, Split T t v D := by
  induction s with
  | @one J x y z a b w q =>
    by_cases e : z = i
    · subst z
      exact ⟨_,.one (a.union y w h c) (.inl b) (.inr j)
        (i:=i) fun d n p v ↦ v.elim (q d n p) (m d n p)⟩
    have l : Gap T y := by
      intro r
      by_cases d : r = i
      · subst r
        exact q _ (Ne.symm e) _ w
      exact m _ d _ h
    exact ⟨_,.join (.one a b w q) (.one c h j m) l⟩
  | join a _ r _ b =>
    obtain ⟨_,A⟩ := b h
    exact ⟨_,.join a A r⟩

public theorem divide [Finite ι] [Nonempty ι] (o : ∀ i, IsClosed (T i))
    (d : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (h : Gap T t) (u : ℝ) :
    ∃ W, Split T t u W := by
  let P := fun v ↦ ∃ W, Split T t v W
  let a := Classical.arbitrary ι
  have p : P t := ⟨_,.one isPreconnected_singleton (mem_singleton t) (mem_singleton t)
    (i:=a) (by rintro i _ _ rfl; exact h i)⟩
  refine isPreconnected_univ.induction₂' (fun x y ↦ P x → P y) ?_
    (fun _ _ _ _ _ _ a b ↦ b ∘ a) (mem_univ t) (mem_univ u) p
  intro x _
  obtain ⟨i,q⟩ : ∃ i, ∀ j, j ≠ i → x ∉ T j := by
    by_cases g : Gap T x
    · exact ⟨a,fun j _ ↦ g j⟩
    obtain ⟨i,j⟩ := not_forall.mp g
    exact ⟨i,fun r v ↦ disjoint_left.mp (d i r v.symm) (not_not.mp j)⟩
  let D := ⋂ j ∈ ({i}ᶜ : Set ι), (T j)ᶜ
  have l : IsOpen D := (Set.toFinite _).isOpen_biInter fun _ _ ↦ (o _).isOpen_compl
  have g : x ∈ D := mem_iInter₂.mpr q
  obtain ⟨r,b,e⟩ := Metric.isOpen_iff.mp l x g
  have z : Only T i (ball x r) := fun j w _ v ↦ mem_iInter₂.mp (e v) j w
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x b)] with y v
  constructor
  · rintro ⟨_,s⟩
    exact s.append isPreconnected_ball (mem_ball_self b) v z
  rintro ⟨_,s⟩
  exact s.append isPreconnected_ball v (mem_ball_self b) z

end
end MandelbrotArea.Periods.Renorm.Separation
