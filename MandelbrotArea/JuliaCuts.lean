module

public import MandelbrotArea.CircleCuts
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Moving the finitely many crossings away from a filled set

Strict signs on compact sets survive small translations.
The finite set of simultaneous zeros can be moved into the
escaping set by an arbitrarily small translation.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma shift_open (k : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∀ᶠ w in 𝓝 (0:ℂ), ∀ x ∈ K, x-w ∈ U := by
  have t : IsOpen ((fun p : ℂ × ℂ ↦ p.2-p.1) ⁻¹' U) :=
    o.preimage (continuous_snd.sub continuous_fst)
  have m : {(0:ℂ)} ×ˢ K ⊆ (fun p : ℂ × ℂ ↦ p.2-p.1) ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = 0 at hx
    change y-x ∈ U
    rw [hx,sub_zero]
    exact s hy
  obtain ⟨A,B,l,_,u,v,g⟩ := generalized_tube_lemma isCompact_singleton k t m
  filter_upwards [l.mem_nhds (u (mem_singleton (0:ℂ)))] with w hw x hx
    using g (show (w,x) ∈ A ×ˢ B from ⟨hw,v hx⟩)

public lemma Shrinking.miss (h : Shrinking c) (e : interior (body c) = ∅)
    (u : U.Finite) (m : K ∈ 𝓝 (0:ℂ)) :
    ∃ w ∈ K, ∀ x ∈ body c, x-w ∉ U := by
  let : Fintype ↥U := u.fintype
  let W (x : ↥U) := (fun z : ℂ ↦ x.val+z) ⁻¹' (body c)ᶜ
  have t : Dense (⋂ x, W x) := dense_iInter_of_isOpen
    (fun _ ↦ (body_compact h.mem).isClosed.isOpen_compl.preimage
      (continuous_const.add continuous_id))
    (fun _ ↦ (interior_eq_empty_iff_dense_compl.mp e).preimage (isOpenMap_add_left _))
  obtain ⟨V,b,o,v⟩ := _root_.mem_nhds_iff.mp m
  obtain ⟨w,q,a⟩ := t.exists_mem_open o ⟨_,v⟩
  refine ⟨w,b a,fun x hx s ↦ ?_⟩
  have d : x-w+w ∉ body c := mem_iInter.mp q ⟨_,s⟩
  exact d (by rwa [sub_add_cancel])

public lemma Shrinking.crossing (h : Shrinking c) (e : interior (body c) = ∅)
    (a : IsCompact U) (b : IsCompact V) {F G : ℂ → ℝ}
    (u : Continuous F) (v : Continuous G)
    (z : ({x | F x = 0} ∩ {x | G x = 0}).Finite)
    (p : ∀ x ∈ U, 0 < F x) (q : ∀ x ∈ V, F x < 0 ∨ G x ≠ 0)
    (r : 0 < G x) (s : G y < 0)
    (A₁ : U ⊆ body c) (A₂ : V ⊆ body c) (B₁ : x ∈ U) (B₂ : y ∈ U) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ x ∈ U, 0 < (f x ^ 2).re) ∧
      (∀ x ∈ V, (f x ^ 2).re < 0 ∨ (f x ^ 2).im ≠ 0) ∧
      0 < (f x ^ 2).im ∧ (f y ^ 2).im < 0 := by
  have P : ∀ᶠ w in 𝓝 (0:ℂ), (∀ t ∈ U, 0 < F (t-w)) ∧
      (∀ t ∈ V, F (t-w) < 0 ∨ G (t-w) ≠ 0) ∧ 0 < G (x-w) ∧ G (y-w) < 0 := by
    have d (z : ℂ) : Tendsto (fun w ↦ G (z-w)) (𝓝 (0:ℂ)) (𝓝 (G z)) := by
      simpa only [comp_def,sub_zero] using
        (v.comp (show Continuous (fun w ↦ z-w) from continuous_const.sub continuous_id)).tendsto (0:ℂ)
    filter_upwards [shift_open a (isOpen_lt continuous_const u) p,
      shift_open b ((isOpen_lt u continuous_const).union
        (isOpen_ne_fun v continuous_const)) q,
      (d x).eventually_const_lt r,(d y).eventually_lt_const s] with w l m i j
      using ⟨l,m,i,j⟩
  obtain ⟨w,⟨l,m,i,j⟩,g⟩ := Shrinking.miss h e z P
  let H (t : ℂ) : ℂ := ⟨F (t-w),G (t-w)⟩
  have k := continuous_id.sub (continuous_const (y:=w))
  have o : Continuous H := by
    simp only [H,Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (u.comp k)).add
      ((Complex.continuous_ofReal.comp (v.comp k)).mul continuous_const)
  have n : ∀ t ∈ body c, H t ≠ 0 := fun t ht f ↦
    g t ht ⟨congrArg Complex.re f,congrArg Complex.im f⟩
  obtain ⟨f,d,A⟩ := Shrinking.square_root h o n
  · refine ⟨f,d,?_,?_,?_,?_⟩
    · intro t ht
      rw [A t (A₁ ht)]
      exact l t ht
    · intro t ht
      rw [A t (A₂ ht)]
      exact m t ht
    · rw [A x (A₁ B₁)]
      exact i
    · rw [A y (A₁ B₂)]
      exact j

public lemma miss (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (u : U.Finite) (m : K ∈ 𝓝 (0:ℂ)) :
    ∃ w ∈ K, ∀ x ∈ body c, x-w ∉ U :=
  Shrinking.miss (finite_shrinking h e) (no_interior h e) u m

public lemma crossing (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (a : IsCompact U) (b : IsCompact V) {F G : ℂ → ℝ}
    (u : Continuous F) (v : Continuous G)
    (z : ({x | F x = 0} ∩ {x | G x = 0}).Finite)
    (p : ∀ x ∈ U, 0 < F x) (q : ∀ x ∈ V, F x < 0 ∨ G x ≠ 0)
    (r : 0 < G x) (s : G y < 0)
    (A₁ : U ⊆ body c) (A₂ : V ⊆ body c) (B₁ : x ∈ U) (B₂ : y ∈ U) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∀ x ∈ U, 0 < (f x ^ 2).re) ∧
      (∀ x ∈ V, (f x ^ 2).re < 0 ∨ (f x ^ 2).im ≠ 0) ∧
      0 < (f x ^ 2).im ∧ (f y ^ 2).im < 0 :=
  Shrinking.crossing (finite_shrinking h e) (no_interior h e) a b u v z p q r s A₁ A₂ B₁ B₂

end
end MandelbrotArea.Periods.Renorm.Julia
