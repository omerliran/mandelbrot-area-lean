module

public import MandelbrotArea.JuliaContinua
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
# Every continuum with a long injective orbit is small

Take a finite cover by connected pieces at the fixed pullback scale.
A separated pair would require too many pieces by the intermediate
value theorem for the distance from the first point.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma counting {ι : Type} [Fintype ι] (S : ι → Set ℂ) (p : 0 < δ)
    (a : IsPreconnected K) (v : ∀ x ∈ K, ∃ i, x ∈ S i)
    (g : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist x y < δ)
    (b : x ∈ K) (d : y ∈ K) : dist x y < (Fintype.card ι:ℝ)*δ := by
  let n := Fintype.card ι
  by_contra! r
  have z (i : Fin (n+1)) : ∃ w ∈ K, dist x w = (i.val:ℝ)*δ := by
    apply a.intermediate_value b d (continuous_const.dist continuous_id).continuousOn
    constructor
    · rw [id_eq,dist_self]
      positivity
    · have m : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      exact (mul_le_mul_of_nonneg_right m p.le).trans r
  choose w k t using z
  choose j f using fun i ↦ v (w i) (k i)
  have M (i u : Fin (n+1)) (m : i < u) (e : j i = j u) : False := by
    have L := f i
    rw [e] at L
    have h := g (j u) _ L _ (f u)
    have l := dist_triangle x (w i) (w u)
    rw [t,t] at l
    have q : (i.val:ℝ)+1 ≤ u.val := by exact_mod_cast (show i.val+1 ≤ u.val from m)
    nlinarith
  obtain ⟨i,u,m,q⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; exact n.lt_succ_self)
  exact (lt_or_gt_of_ne m).elim (fun a ↦ M i u a q) fun a ↦ M u i a q.symm

public theorem Shrinking.injective_shrinks (h : Shrinking c) (e : interior (body c) = ∅)
    (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ K, Piece c K → InjOn (fun z ↦ point c z n) K →
      ∀ x ∈ K, ∀ y ∈ K, dist x y < ε := by
  obtain ⟨r,b,F⟩ := h.compact (body_compact h.mem)
  obtain ⟨T,S,u,l⟩ := Shrinking.pieces h b
  let N : ℝ := Fintype.card ↥T
  have G : 0 ≤ N := by unfold N; positivity
  let d := ε/(N+1)
  have P : 0 < d := by unfold d; positivity
  filter_upwards [F d P] with n g K k v x hx y hy
  let f (z) := point c z n
  let R (i : ↥T) := K ∩ f ⁻¹' S i
  have m (z) (a : z ∈ K) : ∃ i, z ∈ R i := by
    obtain ⟨i,b⟩ := l _ (forward (k.sub a) n)
    exact ⟨i,a,b⟩
  have L (i : ↥T) : ∀ x ∈ R i, ∀ y ∈ R i, dist x y < d := by
    have t := (k.image n).inter_of_shrinking (u i).1 h e
    have a : IsPreconnected (f '' R i) := by
      rw [show f '' R i = (f '' K ∩ S i) from image_inter_preimage f K (S i)]
      exact t.conn
    have j := k.compact.inter_right ((u i).1.compact.isClosed.preimage (cont_point c n))
    exact g i.val.val i.val.property _ (homeo_conn j (cont_point c n)
      (v.mono inter_subset_left) a) (fun _ t ↦ (u i).2 t.2)
  apply (counting R P k.conn m L hx hy).trans
  change N*d < ε
  have A : (N+1)*d = ε := by unfold d; field_simp
  linarith

public theorem injective_shrinks (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ K, Piece c K → InjOn (fun z ↦ point c z n) K →
      ∀ x ∈ K, ∀ y ∈ K, dist x y < ε :=
  Shrinking.injective_shrinks (finite_shrinking h e) (no_interior h e) p

end
end MandelbrotArea.Periods.Renorm.Julia
