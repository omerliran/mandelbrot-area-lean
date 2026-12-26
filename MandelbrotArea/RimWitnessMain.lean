module

public import MandelbrotArea.RimWitnessBasic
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
# The actual capped segment represents the same class at arbitrarily low cuts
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
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}
  {X' Y' : Side S}
  {v : I → ℂ} {t t₀ t₁ : I}
  {U' V' : Set ℂ}

/-- A segment already capped through the inverse islands represents
the full class for its actual lifted ends, at every positive cutoff. -/
public theorem RimLift.full (h : RimLift S Q G η v)
    (d : CapJoin (Q ⁻¹' S.marks) (Q ⁻¹' S.island i) (Q ⁻¹' S.island k) a b γ η ρ)
    (l : Q a ∈ S.marks) (u : Q b ∈ S.marks)
    (e : X.atLabel i) (f : Y.atLabel k)
    (z : LowStart X v) (w : LowFinish Y v) (p : 0 < r) :
    FullClass Q G X Y r d.path := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (show (0:I) < 1 from zero_lt_one)
  obtain ⟨s,t',hs,ht',left,right⟩ := low_times z w p ht ht
  have s₀ : s ∈ Ioo (0:I) 1 := ⟨hs.1,hs.2.trans ht.2⟩
  have t₁ : t' ∈ Ioo (0:I) 1 := ⟨ht.1.trans ht'.1,ht'.2⟩
  obtain ⟨g,low,m⟩ := h.part s₀ t₁ (left ⟨s₀.1,le_rfl⟩) (right ⟨le_rfl,t₁.2⟩)
  refine ⟨by rwa [d.zero],by rwa [d.one],i,k,e,f,?_⟩
  refine cap_witness_parts d.avoids (middle_clock_inner s) (middle_clock_inner t')
    (d.early (preimage_mono (S.island_pool i r)) s₀.2 ?_)
    (d.late (preimage_mono (S.island_pool k r)) t₁.1 ?_) low ?_
  · intro t a
    rw [mem_preimage,← h.project ⟨a.1,a.2.trans_lt s₀.2⟩]
    exact Side.in_pool e (left a)
  · intro t a
    rw [mem_preimage,← h.project ⟨t₁.1.trans_le a.1,a.2⟩]
    exact Side.in_pool f (right a)
  intro t
  rw [middle_clock_cut,d.tipTime,m]

/-- Both ends, including their limiting heights on the actual lift,
and the capped representative are obtained at once. -/
public theorem RimLift.capped (h : RimLift S Q G η v) (c : Continuous Q)
    (d : CapJoin (Q ⁻¹' S.marks) (Q ⁻¹' S.island i) (Q ⁻¹' S.island k) a b γ η ρ)
    (l : Q a ∈ S.marks) (u : Q b ∈ S.marks) :
    ∃ X Y : Side S, X.atLabel i ∧ Y.atLabel k ∧ LowStart X v ∧ LowFinish Y v ∧
      ∀ r : ℝ, 0 < r → FullClass Q G X Y r d.path := by
  obtain ⟨X,Y,e,f,z,w,_⟩ := h.ends c (i := i) (k := k) d.middle.left d.middle.right
  exact ⟨X,Y,e,f,z,w,fun _ p => h.full d l u e f z w p⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
