module

public import MandelbrotArea.StringEnergy
public import MandelbrotArea.CriticalNeighbor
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
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Pullback disks at a finite forward orbit

All intermediate disks are taken over a single disk centered at the
last value. They are marked by the actual critical orbit.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Rigidity.Moving
variable {I J : Finset ℕ} {v₀ t₀ a₀ : ℝ}

public structure Isolated (c : ℂ) (n : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  clear : ∀ i < n, R ≤ dist (critical i c) (critical n c)

@[expose] public def orbitRadius (c : ℂ) (n : ℕ) (R : ℝ) (i : ℕ) :=
  R * ‖dyn c i‖ / ‖dyn c n‖

@[expose] public def Pulls (c : ℂ) (n i : ℕ) (R : ℝ) (g : ℂ → ℂ) :=
  Pullback c (critical n c) (n-i) R g ∧ g 0 = critical i c

public lemma stage (c : ℂ) (i k : ℕ) : (quad c)^[k] (critical i c) = critical (i+k) c := by
  rw [critical_eq,← iterate_add_apply,add_comm,← critical_eq]

public lemma Isolated.pull (h : Isolated c n R) (l : i ≤ n) : ∃ g, Pulls c n i R g :=
  land h.pos (by rw [stage,Nat.add_sub_of_le l]) (fun j b ↦ h.clear j (by omega))

namespace Pulls
variable (h : Pulls c n i R g)
include h

public lemma through (l : i+k ≤ n) :
    Pulls c n (i+k) R ((quad c)^[k] ∘ g) := by
  refine ⟨⟨h.1.pos,fun w m ↦ (iterate_entire _ _ _ (mem_univ _)).comp (h.1.ana _ m),?_⟩,
    by rw [comp_apply,h.2,stage]⟩
  intro w m
  rw [comp_apply,← iterate_add_apply,show n-(i+k)+k = n-i by omega,h.1.solves _ m]

public lemma origin (b : dyn c n ≠ 0) (l : i ≤ n) : ‖deriv g 0‖ = orbitRadius c n R i := by
  have u := h.1.slope Charts.center_mem
  rw [h.2] at u
  have e : dyn c n = mulAt c (critical i c) (n-i) * dyn c i := by
    rw [critical_eq]
    have k := NeutralCycle.weight_add c c (n-i) i
    rw [Nat.sub_add_cancel l] at k
    exact k
  rw [orbitRadius,eq_div_iff (norm_ne_zero_iff.mpr b),e,norm_mul]
  linarith only [congrArg (· * ‖dyn c i‖) u]

public lemma misses (l : i < n) : 0 ∉ g '' disk := by
  rintro ⟨x,m,w⟩
  have a := h.1.slope m
  rw [w,mulAt,Rigidity.precritical_zero (Nat.sub_pos_of_lt l) (show (quad c)^[0] 0 = 0 from rfl),
    norm_zero,zero_mul] at a
  exact h.1.pos.ne a

public lemma quarter (l : i < n) : ‖deriv g 0‖ ≤ 4*‖critical i c‖ := by
  by_contra! e
  apply h.misses l
  apply koebe_quarter h.1.ana h.1.inj
  rw [mem_ball,h.2,dist_zero_left]
  linarith

end Pulls

public theorem Isolated.nonzero (d : Isolated c n R) : dyn c n ≠ 0 := by
  obtain ⟨g,u⟩ := d.pull (Nat.zero_le _)
  have v := u.1.slope Charts.center_mem
  rw [u.2,show critical 0 c = c from rfl,Nat.sub_zero] at v
  exact norm_ne_zero_iff.mp (left_ne_zero_of_mul (v.trans_ne d.pos.ne'))

end
end MandelbrotArea.Periods.Renorm.Visits
