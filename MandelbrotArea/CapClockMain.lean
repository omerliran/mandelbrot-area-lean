module

public import MandelbrotArea.CapClockSeams
public import MandelbrotArea.CapClockLeft
public import MandelbrotArea.CapClockRight
public import MandelbrotArea.CapClockOpen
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
# Recovering the original path after moving its cut times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ τ α β ξ : C(I,ℂ)} {a b s t : I}

/-- Interior cut times give an interior-preserving clock. They need
not be distinct. -/
public theorem capClock_inner (p : a ∈ Ioo (0:I) 1) (q : b ∈ Ioo (0:I) 1)
    (l : t ≠ 0) (r : t ≠ 1) : capClock a b t ∈ Ioo (0:I) 1 := by
  rcases cap_times t with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · rw [capClock_left]
    exact timePart_left p.1 p.2 (fun e => l (Subtype.ext (by simp [leftCut,e])))
  · rw [capClock_middle]
    exact timePart_mid p q u
  rw [capClock_right]
  exact timePart_right q.1 q.2 (fun e => r (Subtype.ext (by simp [rightCut,e])))

/-- Recover a given path from its two outward caps and middle
taken at arbitrary interior cut times. -/
public theorem CapJoin.recover (h : CapJoin M U V x y γ η ρ)
    (m : ∀ t, t ≠ 0 → t ≠ 1 → τ t ∉ M)
    (p : a ∈ Ioo (0:I) 1) (q : b ∈ Ioo (0:I) 1)
    (l : ∀ t, γ t = τ (timePart 0 a t)) (e : ∀ t, η t = τ (timePart a b t))
    (r : ∀ t, ρ t = τ (timePart 1 b t)) : Same M τ h.path := by
  have u (t : I) (v : t ≠ 0) : capClock a b t ≠ 0 := by
    by_cases w : t = 1
    · rw [w,(capClock a b).target]
      exact one_ne_zero
    exact (capClock_inner p q v w).1.ne'
  have v (t : I) (w : t ≠ 1) : capClock a b t ≠ 1 := by
    by_cases k : t = 0
    · rw [k,(capClock a b).source]
      exact zero_ne_one
    exact (capClock_inner p q k w).2.ne
  refine same_reparam m (capClock a b).toContinuousMap (capClock a b).source
    (capClock a b).target u v ?_
  intro t
  change h.path t = τ (capClock a b t)
  rcases cap_times t with ⟨s,rfl⟩|⟨s,rfl⟩|⟨s,rfl⟩
  · rw [capClock_left]
    exact (h.left_time s).trans (l s)
  · rw [capClock_middle]
    exact (h.tipTime s).trans (e s)
  rw [capClock_right]
  exact (h.right_time s).trans (r s)

/-- An arbitrary marked path with suitable tails and a lifted middle
gives a witness for its original class. -/
public theorem cap_witness_parts {Idx : Type} {S : Layout Idx} {X Y : Side S}
    {r : ℝ} {v : C(I,ℂ)} {G : ℂ → ℂ}
    (m : ∀ t, t ≠ 0 → t ≠ 1 → τ t ∉ M)
    (p : a ∈ Ioo (0:I) 1) (q : b ∈ Ioo (0:I) 1)
    (l : ∀ t ≤ a, τ t ∈ U) (k : ∀ t ≥ b, τ t ∈ V)
    (d : LowTips X Y r v) (e : ∀ t, τ (timePart a b t) = G (v t)) :
    CapWitness M U V (τ 0) (τ 1) G X Y r τ := by
  have h := cap_join_parts m p q l k
  exact ⟨_,_,_,v,h,d,e,h.recover m p q (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
