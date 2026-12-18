module

public import MandelbrotArea.RescaleLocal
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
# Rescaling at the parameter under test using two nearby preimages
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity Schottky Contacts

/-- All radii and jumps are now for the specified quadratic map.
The displacement from the critical value is controlled by every
preimage of zero through time n. -/
@[expose] public def Trace (c : ℂ) (n : ℕ) (K B : ℝ) (k : ℕ) : Prop :=
  ∃ (w : ℂ) (T : ℕ → ℕ), (∀ y ∈ zeros c n, dist w c ≤ K * dist y c) ∧
    (∀ i < n, ‖(quad c)^[i] w‖ ≤ 10000) ∧
    T 0 < n ∧ ∀ m < k, Jump c w n B (T (m+1)) (T m)

public theorem trace_pair (s : c ∈ exceptional) (p : 0 < d) (e : 1 ≤ A)
    (u : ∀ y ∈ zeros c n, d ≤ dist y c)
    (z : (quad c)^[n] x = 0) (l : dist x c ≤ K*d)
    (f : ∀ y, Earlier c n y → dist c y ≤ A * dist x y)
    (g : (quad c)^[n] y = 0) (j : y ≠ x)
    (a : 1 ≤ K) (b : 144 ≤ B)
    (v : factor B k*A*dist y x < d) : Trace c n (K+1) B k := by
  have t := one_pos.trans_le e
  have m : 0 < d/A := by positivity
  have w : ∀ i < n, ∀ z ∈ ball x (d/A), (quad c)^[i] z ≠ 0 := by
    intro i h z q r
    have o := u z ⟨i,h.le,r⟩
    rw [dist_comm] at o
    have h' := o.trans (f _ ⟨i,h,r⟩)
    rw [dist_comm x] at h'
    exact (mem_ball.mp q).not_ge ((div_le_iff₀' t).mpr h')
  have h := length_one b k
  have q : 0 < 16*(48*length B k^2) := by positivity
  have x' : ¬ InjOn ((quad c)^[n]) (ball x (safe (d/A)/(16*(48*length B k^2)))) := by
    intro r
    have o : y ∈ ball x (safe (d/A)/(16*(48*length B k^2))) := by
      rw [mem_ball,lt_div_iff₀ q,safe,lt_div_iff₀ (by norm_num),lt_div_iff₀ t]
      unfold factor at v
      linarith only [v]
    exact j (r o (mem_ball_self (div_pos (safe_pos m) q)) (g.trans z.symm))
  obtain ⟨w',m',T,v',l'⟩ := generates m (fun _ _ r ↦ s.2 (mem_iUnion.mpr ⟨_,r⟩)) w b k
    (by linarith only [one_le_pow₀ h (n:=2)]) (by nlinarith) le_rfl x'
  refine ⟨w',T,?_,fun _ i ↦ displaced s z m w m' i,v',l'⟩
  intro z o
  have b' := (mem_ball.mp (safe_sub m m')).le.trans (div_le_self p.le e)
  have J := mul_le_mul_of_nonneg_left (u _ o) (zero_le_one.trans a)
  linarith only [dist_triangle w' x c,b',l,u _ o,J]

public lemma least_zero (s : clear c r (n+1)) (o : 0 < r) :
    ∃ z ∈ zeros c n, 0 < dist z c ∧ ∀ y ∈ zeros c n, dist z c ≤ dist y c := by
  classical
  have F := zeros_finite c n
  obtain ⟨z,l,t⟩ := F.toFinset.exists_min_image (fun z ↦ dist z c)
    ⟨0,F.mem_toFinset.mpr ⟨0,Nat.zero_le _,rfl⟩⟩
  have m := F.mem_toFinset.mp l
  refine ⟨z,m,dist_pos.mpr ?_,fun _ g ↦ t _ (F.mem_toFinset.mpr g)⟩
  rintro rfl
  obtain ⟨i,j,v⟩ := m
  exact s _ (mem_ball_self o) _ (Nat.lt_succ_of_le j) ((critical_eq _ _).trans v)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
