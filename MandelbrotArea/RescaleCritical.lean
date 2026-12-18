module

public import MandelbrotArea.RescaleRealized
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Arbitrarily long traces with large growth on the original critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity Schottky Contacts
variable {D H : ℝ}

/-- The whole trace in the actual critical orbit. -/
@[expose] public def CriticalTrace (c : ℂ) (n : ℕ) (K : ℝ) (k : ℕ) : Prop :=
  ∃ T : ℕ → ℕ, T 0 < n ∧ ∀ m < k, Active c n K (T (m+1)) (T m)

public theorem MarkedPair.trace (s : c ∈ exceptional) (u : clear c R n) (o : 0 < r)
    (t : Core c R r D H) (b : 144 ≤ B) (p : 144 ≤ K) (a : threshold H K < B)
    (m : MarkedPair c n T (factor B k) R r) : CriticalTrace c n K k := by
  obtain ⟨d,A,x,y,Y,q,e,r',z,_,f,g,j,v⟩ := m
  have h := one_pos.trans_le e
  have m' : 0 < d/A := by positivity
  have w : ∀ i < n, ∀ z ∈ ball x (d/A), (quad c)^[i] z ≠ 0 := by
    intro i h' z l Q
    have b' := r' z ⟨i,h'.le,Q⟩
    rw [dist_comm] at b'
    have k := b'.trans (f _ ⟨i,h',Q⟩)
    rw [dist_comm x] at k
    exact (mem_ball.mp l).not_ge ((div_le_iff₀' h).mpr k)
  have y' := length_one b k
  have l : 0 < 16*(48*Rescaling.length B k^2) := by positivity
  have x' : ¬ InjOn ((quad c)^[n]) (ball x (safe (d/A)/(16*(48*Rescaling.length B k^2)))) := by
    intro V
    have P : y ∈ ball x (safe (d/A)/(16*(48*Rescaling.length B k^2))) := by
      rw [mem_ball,lt_div_iff₀ l,safe,lt_div_iff₀ (by norm_num),lt_div_iff₀ h]
      unfold factor at v
      linarith only [v]
    exact j (V P (mem_ball_self (div_pos (safe_pos m') l)) (g.trans z.symm))
  obtain ⟨w',i',T',v',l'⟩ := generates m' (fun _ _ r ↦ s.2 (mem_iUnion.mpr ⟨_,r⟩)) w b k
    (by linarith only [one_le_pow₀ y' (n:=2)]) (by nlinarith) le_rfl x'
  have dist' := mem_ball.mp i'
  unfold safe at dist'
  have tr := Rescaling.transport u t o Y m' (by linarith only [dist',m'] : dist w' x ≤ d/A/2) w
  exact ⟨T',v',fun m g ↦ realized s p a tr (l' m g)⟩

public theorem critical_trace (s : c ∈ exceptional) (d : ¬Ample c)
    (p : 0 < δ) (a : 0 < A) (k : 144 ≤ K) (m : ℕ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n → CriticalTrace c n K m := by
  obtain ⟨_,_,f⟩ := forced_marked p
  obtain ⟨B,b,u⟩ := ((eventually_ge_atTop (144:ℝ)).and
    (eventually_gt_atTop (threshold (travelCost δ) K))).exists
  filter_upwards [f s d a (zero_lt_one.trans_le (factor_one b m))] with n h
  intro y z
  obtain ⟨R,r,D,j,l,t,E⟩ := h y z
  exact E.trace s j l t b k u

public theorem critical_trace_coverage (s : c ∈ exceptional)
    (p : 0 < δ) (a : 0 < A) (k : 144 ≤ K) (m : ℕ)
    (f : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧ ¬CriticalTrace c n K m) :
    Ample c := by
  by_contra h
  obtain ⟨_,⟨y,z,v⟩,g⟩ := (f.and_eventually (critical_trace s h p a k m)).exists
  exact v (g y z)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
