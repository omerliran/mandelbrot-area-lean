module

public import MandelbrotArea.IsolatedInvariant
public import MandelbrotArea.DiskLift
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Pulling disks back inside a quadratic-like restriction

The disks need only avoid the critical orbit under the return map.
They are allowed to meet intermediate critical values of the large
polynomial. The two disk coordinates produce all lifts staying in the
prescribed restriction.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public lemma return_step (p : x ∈ filled f U) : f x ∈ filled f U :=
  fun i ↦ p (i+1)

public lemma return_back (p : x ∈ U) (v : f x ∈ filled f U) : x ∈ filled f U := by
  rintro (_|n)
  · exact p
  exact v n

public lemma one_branch (s : QuadraticLike f U V) (a : AnalyticOnNhd ℂ g disk)
    (u : MapsTo g disk V) (b : ∀ z ∈ disk, g z ≠ f 0) (p : x ∈ U) (e : f x = g 0) :
    ∃ h, AnalyticOnNhd ℂ h disk ∧ MapsTo h disk U ∧ h 0 = x ∧ ∀ z ∈ disk, f (h z) = g z := by
  obtain ⟨φ,ψ,v,w,t,k⟩ := s.degree_two
  obtain ⟨y,j,rfl⟩ := v.bij.surjOn p
  obtain ⟨l,d,m,r⟩ := ReturnJet.factor_chart w a u
  have c : (0:ℂ) ∈ disk := Charts.center_mem
  have Y : l 0 = quad 0 y := by
    rw [quad,add_zero]
    exact w.bij.injOn (m c) (disk_square j)
      ((r 0 c).trans (e.symm.trans (k _ j)))
  have n (z) (i : z ∈ disk) : l z - (0:ℂ) ≠ 0 := by
    rw [sub_zero]
    intro E
    apply b z i
    rw [← r _ i,E,← t,k _ c,zero_pow (by decide : (2:ℕ) ≠ 0),t]
  obtain ⟨q,o,J,L⟩ := ReturnJet.root_chart d Y n
  have D (z) (i : z ∈ disk) : q z ^ 2 = l z := by simpa only [quad,add_zero] using L z i
  have Q : MapsTo q disk disk := fun z i ↦ disk_unsquare (by rw [D _ i]; exact m i)
  refine ⟨φ ∘ q,fun z i ↦ (v.analytic _ (Q i)).comp (o z i),v.bij.mapsTo.comp Q,
    by rw [comp_apply,J],fun z i ↦ ?_⟩
  rw [comp_apply,k _ (Q i),D _ i,r _ i]

public theorem many_branches (s : QuadraticLike f U V) (a : AnalyticOnNhd ℂ g disk)
    (u : MapsTo g disk (V \ X)) (p : x ∈ filled f U) (e : f^[n] x = g 0)
    (b : f 0 ∈ X) (l : MapsTo f X X) :
    ∃ h, AnalyticOnNhd ℂ h disk ∧ h 0 = x ∧ (∀ z ∈ disk, f^[n] (h z) = g z) ∧
      (∀ z ∈ disk, g z ∈ filled f U → h z ∈ filled f U) ∧
      (0 < n → MapsTo h disk U) := by
  induction n generalizing x with
  | zero => exact ⟨g,a,e.symm,fun _ _ ↦ rfl,fun _ _ ↦ id,by simp⟩
  | succ n ih =>
    obtain ⟨H,d,t,v,w,j⟩ := ih (return_step p) e
    have y : MapsTo H disk V := by
      intro z i
      rcases Nat.eq_zero_or_pos n with rfl|m
      · exact (show H z = g z from v _ i).symm ▸ (u i).1
      exact s.inside (subset_closure (j m i))
    have o (z : ℂ) (i : z ∈ disk) (q : H z = f 0) : False :=
      (u i).2 (by rw [← v _ i,q]; exact l.iterate n b)
    obtain ⟨h,r,m,k,F⟩ := one_branch s d y o (p 0) t.symm
    refine ⟨h,r,k,fun z i ↦ ?_,fun z i L ↦ return_back (m i) ?_,fun _ ↦ m⟩
    · rw [iterate_succ_apply,F _ i,v _ i]
    rw [F _ i]
    exact w _ i L

end
end MandelbrotArea.Periods.Renorm.Envelope
