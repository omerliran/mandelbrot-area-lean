module

public import MandelbrotArea.SolidUnions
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Holomorphic tests on translated little filled sets

Escape from the defining disk can be tested by a single entire function
after a point-dependent number of iterates. All these tests stay uniformly
bounded on the full bounded-orbit set, even at a satellite level.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

open Expansion Tip Julia

@[expose] public def tile (c : ℂ) (q : ℕ) (U : Set ℂ) (i : ℕ) :=
  (quad c)^[i] '' filled ((quad c)^[q]) U

public lemma entire (c : ℂ) (i : ℕ) : Differentiable ℂ ((quad c)^[i]) :=
  fun z ↦ (iterate_entire _ _ z (mem_univ _)).differentiableAt

public lemma body_full (c : ℂ) : solid (body c) ⊆ body c :=
  fun _ a i ↦ a _ (entire c i) 2 (by norm_num) fun _ v ↦ v i

public lemma tile_zero (c : ℂ) (q : ℕ) (U : Set ℂ) :
    tile c q U 0 = filled ((quad c)^[q]) U := image_id _

public lemma tile_conn (h : Level c q U V) (i : ℕ) :
    IsConnected (tile c q U i) :=
  h.connected.image _ (entire _ _).continuous.continuousOn

public lemma restricted_test (t : 0 < q) (h : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U)
    (l : i ≤ q) : Tested (tile c q U i) (body c) := by
  let K := filled ((quad c)^[q]) U
  have u : K ⊆ U := fun _ m ↦ m 0
  have k := h.compact
  obtain ⟨φ,_,d,_⟩ := h.degree_two
  have m := small_disk d k ⟨_,z⟩ u
  obtain ⟨B,L⟩ := orbit_bound (c:=c) t h.relatively_compact
  have b : c ∈ M := ⟨B,L 0 (fun i ↦ subset_closure (z i))⟩
  have s := body_compact b
  obtain ⟨M,p,a⟩ := uniform s (s.inter_right h.open_source.isClosed_compl)
    (A:=K) (fun _ w t ↦ w.2 (m t))
  refine ⟨k.image (entire _ _).continuous,?_,M,p,_,iterate_open c i U h.open_source,
    image_mono u,?_⟩
  · rintro _ ⟨x,y,rfl⟩
    exact (bounded_of b (L _ (fun n ↦ subset_closure (y n)))).advance i
  rintro _ ⟨y,e,rfl⟩ w t
  have v : ¬ ∀ n : ℕ, ((quad c)^[q])^[n] y ∈ U := fun j ↦ t ⟨y,j,rfl⟩
  obtain ⟨n,v⟩ := not_forall.mp v
  have r : i ≤ q*n := l.trans (Nat.le_mul_of_pos_right q
    (Nat.pos_of_ne_zero (fun g ↦ v (g.symm ▸ e))))
  let G := (quad c)^[q*n-i]
  have f (z) : G ((quad c)^[i] z) = ((quad c)^[q])^[n] z := by
    unfold G
    rw [← iterate_add_apply,Nat.sub_add_cancel r,iterate_mul]
  obtain ⟨g,j,d',o,t'⟩ := a (G ((quad c)^[i] y)) ⟨forward w _,by rwa [f]⟩
  refine ⟨g ∘ G,j.comp (entire _ _),?_,fun _ z ↦ o _ (forward z _),t'⟩
  rintro _ ⟨x,j,rfl⟩
  apply d'
  rw [f]
  intro m
  rw [← iterate_add_apply]
  exact j _

public lemma tile_test (h : Level c q U V) (l : i ≤ q) : Tested (tile c q U i) (body c) :=
  restricted_test h.pos h.restriction h.critical l

public theorem tile_family (h : Level c q U V) (l : i ≤ q) :
    Family (body c) (tile c q U i) := .single (tile_test h l)

public theorem central (h : Level c q U V) :
    Family (body c) (filled ((quad c)^[q]) U) := by
  simpa only [tile_zero] using tile_family h (Nat.zero_le q)

end
end MandelbrotArea.Periods.Renorm.Envelope
