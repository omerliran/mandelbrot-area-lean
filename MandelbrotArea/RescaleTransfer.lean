module

public import MandelbrotArea.RescaleRelative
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
# Comparisons between the critical orbit and a terminal orbit on the same parameter disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky
variable {D H M : ℝ}

/-- Cost of going to a contact, back on its branch, and across a
half disk in the original dynamical plane. -/
@[expose] public def price (H K : ℝ) :=
  Punctures.cost 2 (Punctures.cost H (Punctures.cost H K))

public lemma price_one (k : 1 ≤ K) (H : ℝ) : 1 ≤ price H K :=
  cost_one (cost_one (cost_one k H) H) 2

@[expose] public def Transported (c w : ℂ) (n : ℕ) (H : ℝ) :=
  ∀ K : ℝ, 1 ≤ K → ∀ i q, i+1+q < n → ∀ y, (quad c)^[q] y = 0 →
    Relative K (price H K) (sqsize c c i) (dist y c) (sqsize c w i) (dist y c)

public theorem transport (b : clear c R n) (h : Core c R r D H) (o : 0 < r)
    (a : x ∈ marks c n R r)
    (p : 0 < d) (v : dist w x ≤ d/2)
    (m : ∀ j < n, ∀ z ∈ ball x d, (quad c)^[j] z ≠ 0) :
    Transported c w n H := by
  obtain ⟨g,u,rfl,t,l,e⟩ := a
  have y := ball_subset_closedBall l
  have z : c ∈ closedBall c r := mem_closedBall_self o.le
  intro K k i q f Y Q
  obtain ⟨Z,j,rfl⟩ := Punctures.extend b (h.inside z) (by omega) Q
  have G : ∀ a ∈ ball c R, Z a ≠ a := j.ne b (by omega)
  have N (a) (v : a ∈ ball c R) (m) (w : m < n) : (quad a)^[m] a ≠ 0 := by
    rw [← critical_eq]
    exact b _ v m w
  have W (a) (v : a ∈ ball c R) (m) (w : m < n) : (quad a)^[m] (g a) ≠ 0 :=
    fun h' ↦ depth_lt b v w le_rfl h' (u.ends _ v)
  have B := carry_orbit h z y k analyticOnNhd_id analyticOnNhd_id j.ana N G j.ends f
  have C := carry_orbit h y z (cost_one k H) analyticOnNhd_id u.ana j.ana W G j.ends f
  simp only [e] at B C
  have L : Core (g c) d (d/2) (d/2) 2 := ⟨half_pos p,by linarith,by linarith⟩
  have E := carry_orbit (f:=fun _ ↦ c) (Y:=fun _ ↦ Z c) L
    (mem_closedBall_self (half_pos p).le) (mem_closedBall.mpr v)
    (cost_one (cost_one k H) H) analyticOnNhd_const analyticOnNhd_id analyticOnNhd_const
    (fun a t i l ↦ m i l a t) (fun _ _ ↦ G c (h.inside z))
    (fun _ _ ↦ j.ends c (h.inside z)) f
  exact (B.trans C).trans E

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
