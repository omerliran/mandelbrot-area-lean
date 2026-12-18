module

public import MandelbrotArea.UniformReturn
public import MandelbrotArea.DistortionData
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
# Retaining the full list of cuts of a first wide pullback
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- The price of multiplicative distortion at the mark of the inverse branch. -/
@[expose] public def price (c : ℂ) (R τ : ℝ) (i : ℕ) := τ * R * ‖dyn c i‖

public structure Step where
  target : ℂ → ℂ
  source : ℂ → ℂ
  mark : ℂ
  cut : ℂ → ℂ

@[expose] public def Step.margin (d : Step) := 1 - ‖d.mark‖

@[expose] public def Step.width (d : Step) (R : ℝ) := Univalent.Cut.radius d.target d.mark / R

@[expose] public def Step.mass (d : Step) (R τ : ℝ) := Renorm.Contraction.Carve.weight d.source d.mark R τ

@[expose] public def Step.after (d : Step) := (d.target ∘ d.cut) '' Renorm.disk

public structure Cuts where
  indices : Finset ℕ
  data : ℕ → Step

@[expose] public def Cuts.empty : Cuts :=
  ⟨∅,fun _ ↦ ⟨id,id,0,id⟩⟩

@[expose] public def Cuts.add (Q : Cuts) (i : ℕ) (d : Step) : Cuts :=
  ⟨insert i Q.indices, update Q.data i d⟩

@[expose] public def Cuts.sum (Q : Cuts) (F : ℕ → Step → ℝ) :=
  ∑ j ∈ Q.indices, F j (Q.data j)

variable {Q : Cuts} {d : Step}

public lemma Cuts.add_sum (a : i ∉ Q.indices) (d : Step) (F : ℕ → Step → ℝ) :
    (Q.add i d).sum F = Q.sum F + F i d := by
  unfold sum add
  dsimp only
  rw [Finset.sum_insert a,update_self,add_comm]
  exact congrArg (· + F i d) (Finset.sum_congr rfl fun j m ↦ by
    rw [update_of_ne (show j ≠ i from fun e ↦ a (e ▸ m))])

/-- Each retained mark was encountered by the branch through the given trace. -/
public structure Entry (c : ℂ) (R τ L : ℝ) (n : ℕ) (S : Set ℂ) (j : ℕ) (d : Step) :
    Prop where
  visit : Visit c R τ j d.target d.source d.mark
  through : trace c S n j ⊆ d.source '' Renorm.disk
  expensive : L ≤ price c R τ j
  paid : Payment c R τ j d.source d.mark
  trim : Trim d.mark d.cut

/-- The cut record also retains the target images. In particular, after every
cut all subsequent targets and the final target lie in its remaining image. -/
public structure History (c : ℂ) (R τ L : ℝ) (n : ℕ) (S : Set ℂ)
    (i : ℕ) (f : ℂ → ℂ) (Q : Cuts) : Prop where
  earlier : ∀ j ∈ Q.indices, j < i
  entries : ∀ j ∈ Q.indices, Entry c R τ L n S j (Q.data j)
  nested : ∀ j ∈ Q.indices, ∀ k ∈ Q.indices, j < k →
    (Q.data k).target '' Renorm.disk ⊆ (Q.data j).after
  inside : ∀ j ∈ Q.indices, f '' Renorm.disk ⊆ (Q.data j).after
  area : Q.sum (fun _ d ↦ (d.width R)^2) + Univalent.Cut.area f R ≤ 1048576
  loss : 1024 * R - ‖deriv f 0‖ ≤ 2048 * R * Q.sum (fun _ d ↦ d.margin^2)

public lemma History.empty (p : 0 < R) (u : Chart c R 0 f f)
    (e : ‖deriv f 0‖ = 1024 * R) : History c R τ L n S 0 f Cuts.empty := by
  refine ⟨by simp [Cuts.empty],by simp [Cuts.empty],by simp [Cuts.empty],
    by simp [Cuts.empty],?_,?_⟩
  · simpa [Cuts.empty,Cuts.sum] using area_bound p u.bound
  simp [Cuts.empty,Cuts.sum,e]

public lemma History.skip (b : History c R τ L n S i f Q) :
    History c R τ L n S (i+1) f Q :=
  ⟨fun j m ↦ Nat.lt_succ_of_lt (b.earlier j m), b.entries,b.nested,b.inside,b.area,b.loss⟩

public lemma History.fresh (b : History c R τ L n S i f Q) : i ∉ Q.indices :=
  fun a ↦ lt_irrefl _ (b.earlier i a)

public lemma History.add (b : History c R τ L n S i d.target Q) (p : 0 < R)
    (e : Entry c R τ L n S i d) :
    History c R τ L n S (i+1) (d.target ∘ d.cut) (Q.add i d) := by
  have u (j) (a : j ∈ Q.indices) : (Q.add i d).data j = Q.data j :=
    update_of_ne (b.earlier j a).ne _ _
  have v : (Q.add i d).data i = d := update_self _ _ _
  have z := e.visit.chart
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j a
    rcases Finset.mem_insert.mp a with rfl|a
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (b.earlier j a)
  · intro j a
    rcases Finset.mem_insert.mp a with rfl|a
    · rwa [v]
    rw [u _ a]
    exact b.entries j a
  · intro j a k h l
    have m : j ∈ Q.indices := (Finset.mem_insert.mp a).resolve_left (by
      rcases Finset.mem_insert.mp h with rfl|h
      · exact l.ne
      exact (lt_trans l (b.earlier k h)).ne)
    rw [u _ m]
    rcases Finset.mem_insert.mp h with rfl|h
    · rw [v]
      exact b.inside j m
    rw [u _ h]
    exact b.nested j m k h l
  · intro j a
    rcases Finset.mem_insert.mp a with rfl|a
    · rw [v]
      exact Subset.rfl
    rw [u _ a,image_comp]
    exact (image_mono e.trim.into.image_subset).trans (b.inside j a)
  · rw [Cuts.add_sum b.fresh]
    have t := e.trim.area_loss z.target (mem_ball_zero_iff.mp e.visit.inside) p z.bound
    change Univalent.Cut.area (d.target ∘ d.cut) R + (d.width R)^2 ≤ _ at t
    linarith only [b.area,t]
  rw [Cuts.add_sum b.fresh]
  have t := e.trim.deriv_loss z.target z.bound z.base
  change _ - _ ≤ 2048 * R * d.margin^2 at t
  linarith only [b.loss,t]

end
end MandelbrotArea.Periods.Surgery
