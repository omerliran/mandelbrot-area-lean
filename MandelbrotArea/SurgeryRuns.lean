module

public import MandelbrotArea.SurgeryBudget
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
# The finite construction at arbitrarily small scales of every infinitely renormalizable parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- A complete record up to the first encounter below threshold. -/
public structure Run (c : ℂ) (R τ L : ℝ) where
  n : ℕ
  start : Set ℂ
  first : First c R τ n start
  small : τ ≤ 1/8
  i : ℕ
  le : i ≤ n
  target : ℂ → ℂ
  source : ℂ → ℂ
  mark : ℂ
  cuts : Cuts
  history : History c R τ L n start i target cuts
  through : trace c start n i ⊆ source '' Renorm.disk
  visit : Visit c R τ i target source mark
  terminal : price c R τ i < L

private def Going (c : ℂ) (R τ L : ℝ) (n : ℕ) (S : Set ℂ) (i : ℕ) :=
  ∃ f g Q, History c R τ L n S i f Q ∧ Chart c R i f g ∧
    trace c S n i ⊆ g '' Renorm.disk

private lemma Going.step (a : Going c R τ L n S i) (p : First c R τ n S) (t : τ ≤ 1/8)
    (e : i ≤ n) (u : Budget C) (l : limit C ≤ L) (z : ¬ Nonempty (Run c R τ L)) :
    ∃ f g Q, History c R τ L n S (i+1) f Q ∧ Chart c R i f g ∧
      trace c S n i ⊆ g '' Renorm.disk ∧ c ∉ g '' Renorm.disk := by
  obtain ⟨f,g,Q,b,w,m⟩ := a
  by_cases s : c ∈ g '' Renorm.disk
  · obtain ⟨v,y,h⟩ := s
    have k : 256 * R ≤ ‖deriv f 0‖ := by linarith [b.depth p.pos u l,p.pos]
    have j := visit p t e w k m y h
    have d : L ≤ price c R τ i :=
      le_of_not_gt (fun r ↦ z ⟨⟨n,S,p,t,i,e,f,g,v,Q,b,m,j,r⟩⟩)
    obtain ⟨q,x⟩ := j.paid u p.pos p.rate (l.trans d)
    obtain ⟨φ,F⟩ := trim q (mem_ball_zero_iff.mp y)
    have a : Entry c R τ L n S i ⟨f,g,v,φ⟩ := ⟨j,m,d,x,F⟩
    refine ⟨f ∘ φ,g ∘ φ,_,b.add p.pos a,w.carve F,?_,w.avoids F y h⟩
    rw [image_comp]
    exact (w.inner k m (lands p e)).trans (image_mono F.central)
  exact ⟨_,_,_,b.skip,w,m,s⟩

/-- This is the actual critical pullback construction. It needs no
straightening map and makes no separation assumption in parameter space. -/
public theorem construct (p : First c R τ n S) (t : τ ≤ 1/8) (u : Budget C)
    (l : limit C ≤ L) : Nonempty (Run c R τ L) := by
  by_contra z
  have all (i) (e : i ≤ n) : Going c R τ L n S i := by
    induction i with
    | zero =>
      have a : trace c S n 0 ⊆ ball 0 R := by
        rw [trace,Nat.sub_zero]
        exact p.wide.2.2.1.image_subset
      obtain ⟨f,w,m,d⟩ := Carve.start c p.pos a
      exact ⟨_,_,_,History.empty p.pos w d,w,m⟩
    | succ i ih =>
      obtain ⟨f,g,Q,b,w,m,s⟩ := (ih (by omega)).step p t (by omega) u l z
      obtain ⟨φ,h,k⟩ := w.lift s (Carve.connected p _) ((steps e).mono_right m)
      exact ⟨_,_,_,b,h,k⟩
  obtain ⟨_,_,_,_,_,m,d⟩ := (all n le_rfl).step p t le_rfl u l z
  exact d (m ⟨c,p.wide.2.1,by simp⟩)

public lemma Run.cost (a : Run c R τ L) (u : Budget C) :
    a.cuts.cost c R τ ≤ 512 * (C + 1048576) :=
  a.history.cost a.first.pos u

public lemma Run.after (a : Run c R τ L) : ‖dyn c (a.i+1)‖ < 2048 * L / τ := by
  have b : τ*R*‖dyn c a.i‖ < L := a.terminal
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,lt_div_iff₀ a.first.rate]
  linarith only [b,mul_le_mul_of_nonneg_right a.visit.near.le
    (mul_nonneg (norm_nonneg (dyn c a.i)) a.first.rate.le)]

/-- Universal times and constants for later use by deformation theorems. -/
@[expose] public def Available (τ C : ℝ) :=
  0 < τ ∧ Budget C ∧ ∀ c, InfiniteReturns c → ∀ L, limit C ≤ L → ∀ δ : ℝ, 0 < δ →
    ∀ m : ℕ, ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ a : Run c R τ L,
      m ≤ a.i ∧ (∀ j ∈ a.cuts.indices, m ≤ j) ∧ a.cuts.cost c R τ ≤ 512*(C+1048576)

public theorem available : ∃ τ C, Available τ C := by
  obtain ⟨C,u⟩ := Carve.budget
  obtain ⟨τ,p,t,w⟩ := first_large
  refine ⟨τ,C,p,u,fun c s L l δ d m ↦ ?_⟩
  obtain ⟨ε,r,b,h⟩ := avoid_finite s d (Finset.range m)
  obtain ⟨R,y,k,n,S,g⟩ := w c s (ε/1024) (by positivity)
  obtain ⟨a⟩ := construct g t u l
  have late {j f g v} (q : Visit c R τ j f g v) : m ≤ j :=
    le_of_not_gt (fun l ↦ by linarith [q.near,h _ (Finset.mem_range.mpr l)])
  exact ⟨R,y,by linarith,a,late a.visit,fun j z ↦ late (a.history.entries j z).visit,a.cost u⟩

end
end MandelbrotArea.Periods.Surgery
