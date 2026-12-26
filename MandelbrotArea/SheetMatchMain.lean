module

public import MandelbrotArea.SheetMatchPair
public import MandelbrotArea.SheetMatchDisk
public import MandelbrotArea.SheetMatchCut
public import MandelbrotArea.SheetMatchRecover
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Recovering the physical sheet from one marked class
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {X' Y' : Side S} {s : ℝ} {g T : ℂ → ℂ}
  {v w χ : C(I,ℂ)} {F H : I × I → ℂ}

/-- Lift the cleared square on the target and recover the physical
sheet by comparing just the first tip track. -/
public theorem FullClass.compare_at [Fintype Idx]
    (h : FullClass (P ∘ quad x)^[j] G X Y r τ)
    (k : FullClass (P ∘ quad x)^[j] R X' Y' r τ)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (b : PhysicalSheet S (P ∘ quad x)^[j] R)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) (c : Cycles m x P) (pos : 0 < m)
    (e : S.marks = labels m x) : SheetMatch G R X Y X' Y' := by
  obtain ⟨i,l,h₀,k₀⟩ := h.common k d q
  obtain ⟨η,ξ,v,w,F,u,t,ev,ew,f⟩ := h₀.full_cut (push_cont x P j) k₀ p q
  have s (z) : (P ∘ quad x)^[j] (η z) = S.proj (v z) := by
    rw [ev,a.over _ (u.inside z)]
  have n (z) : (P ∘ quad x)^[j] (ξ z) = S.proj (w z) := by
    rw [ew,b.over _ (t.inside z)]
  obtain ⟨H,χ,o,l₀,l₁,mχ⟩ := f.clear_project
    (fun z => by rw [s]; exact S.cover.into (u.inside z))
    (fun z => by rw [n]; exact S.cover.into (t.inside z)) d p q c pos e
  obtain ⟨Z,g,D,L,y,X₀,Y₀⟩ := o.align u t
    (fun z => (project_iterate x P j η z).trans (s z))
    (fun z => (project_iterate x P j ξ z).trans (n z)) q
  exact ⟨g,D,X₀,Y₀,a.recover c e b D L (t.inside 0) (y 0)
    (l₀.trans (ev 0)) (l₁.trans (ew 0)) mχ⟩

/-- Simultaneous identification holds for all representatives of one
marked class, even with different positive cutoffs. -/
public theorem FullClass.compare [Fintype Idx]
    (h : FullClass (P ∘ quad x)^[j] G X Y r τ)
    (k : FullClass (P ∘ quad x)^[j] R X' Y' s ξ)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (b : PhysicalSheet S (P ∘ quad x)^[j] R)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) (u : s ≤ 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (z : Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ) :
    SheetMatch G R X Y X' Y' :=
  ((h.same z).mono (le_max_left r s)).compare_at (k.mono (le_max_right r s))
    a b d (lt_max_of_lt_left p) (max_le q u) c pos e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
