module

public import MandelbrotArea.SurgeryReturnFrames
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
# An equivalent contact condition using only fixed-length return blocks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

@[expose] public def disk (c : ℂ) (q : ℕ) (U : Set ℂ) (δ : ℝ) (m : ℕ)
    (B : ℝ) (f : ℂ → ℂ) :=
  AnalyticOnNhd ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = c ∧
    ∀ z ∈ ball (0:ℂ) 1, Frame c q U δ (f z) m B

public lemma disk.full (h : disk c q U δ m B f) (buf : Gate c q U δ) :
    diskAt f c (m*q) (B/δ^q) :=
  ⟨h.1,h.2.1,h.2.2.1,fun _ l ↦ (h.2.2.2 _ l).region buf⟩

public lemma disk.trim (buf : Gate c q U δ) (a : Level c q U W) (p : 0 < t) (l : t ≤ 1)
    (h : diskAt f c n B) (v : ∀ w, ‖w‖ ≤ t → tracks c (f w) n δ) :
    disk c q U δ (n/q) (B/δ^q) (narrow t f) := by
  have b := h.narrowed p l
  refine ⟨b.1,b.2.1,b.2.2.1,fun z m ↦ ?_⟩
  exact buf.rounded a (v _ (mem_ball_zero_iff.mp (scale_ball p m)).le) (b.2.2.2 m)

/-- For this definition no tower is specified. -/
@[expose] public def reachable (c : ℂ) :=
  ∃ B s, 1 ≤ B ∧ 0 < s ∧ s < 1 ∧ ∃ᶠ n in atTop,
    ∃ f, diskAt f c n B ∧ ∃ w, ‖w‖ < s ∧ dyn (f w) n = 0

/-- In this definition a single fixed return map is used at every
step. Only its return times and derivatives at block endpoints occur. -/
@[expose] public def landed (c : ℂ) (q : ℕ) (U : Set ℂ) (δ : ℝ) :=
  ∃ B s, 1 ≤ B ∧ 0 < s ∧ s < 1 ∧ ∃ᶠ m in atTop,
    ∃ f, disk c q U δ m B f ∧ ∃ w, ‖w‖ < s ∧
      ∃ V : ↑components, (central V).val = f w ∧ q ∣ period V ∧ period V ≤ m*q

public lemma landed.reachable' (t : landed c q U δ) (buf : Gate c q U δ) :
    reachable c := by
  obtain ⟨B,s,b,r,l,e⟩ := t
  refine ⟨_,s,buf.charge b,r,l,frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨m,j,f,h,w,d,V,v,_,k⟩ := frequently_atTop.mp e N
  refine ⟨m*q,j.trans (Nat.le_mul_of_pos_right _ buf.period_pos'),f,h.full buf,w,d,?_⟩
  rw [← v]
  exact center_zero k

public theorem equivalent (u : InfiniteReturns c) (a : Level c q U W)
    (buf : Gate c q U δ) : reachable c ↔ landed c q U δ := by
  refine ⟨?_,fun h ↦ h.reachable' buf⟩
  rintro ⟨B,s,b,r,l,e⟩
  let t := (1+s)/2
  have j : s < t := by unfold t; linarith
  have v := r.trans j
  have d : t < 1 := by unfold t; linarith
  refine ⟨_,s/t,buf.charge b,div_pos r v,(div_lt_one v).mpr j,frequently_atTop.mpr ?_⟩
  intro N
  have g := frontierCross_tracks u b v.le d buf.pos
  obtain ⟨n,m,⟨f,h,w,k,z⟩,y⟩ := frequently_atTop.mp (e.and_eventually g) (N*q)
  have x := y f h (h.frontierCross_of_zero u.exceptional_mem.2 (k.trans j).le d z)
  refine ⟨n/q,(Nat.le_div_iff_mul_le a.pos).mpr m,_,disk.trim buf a v d.le h x,w/t,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg v.le]
    exact div_lt_div_of_pos_right k v
  rw [narrow_eval v]
  exact buf.rounded_zero (x w (k.trans j).le) z

end Tower

end
end MandelbrotArea.Periods.Surgery
