module

public import MandelbrotArea.SurgeryBlockLift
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
# Lifting a target omitting only the block-indexed critical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}


public lemma motion (c : ℂ) (q i n : ℕ) :
    (quad c)^[n*q] (critical (i*q) c) = critical ((i+n)*q) c := by
  rw [critical_eq,critical_eq,← iterate_add_apply,add_mul,add_comm]

public lemma phase (c : ℂ) (n : ℕ) :
    critical n c = quad c (point c 0 n) := by
  rw [point,← iterate_succ_apply' (quad c),zero_start]

public theorem lift_many (d : QuadraticLike ((quad c)^[q]) S W) (p : 0 < q)
    (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk (quad c '' S))
    (h : ∀ j < n, critical (j*q) c ∉ f '' Renorm.disk)
    (b : ∀ j ≤ n, (quad c)^[j*q] x ∈ quad c '' S)
    (e : (quad c)^[n*q] x = f 0) :
    ∃ g, AnalyticOnNhd ℂ g Renorm.disk ∧ MapsTo g Renorm.disk (quad c '' S) ∧
      g 0 = x ∧ ∀ z ∈ Renorm.disk, (quad c)^[n*q] (g z) = f z := by
  induction n generalizing f with
  | zero =>
    simp only [zero_mul,iterate_zero_apply] at e
    exact ⟨f,a,m,e.symm,fun z _ ↦ by rw [zero_mul,iterate_zero_apply]⟩
  | succ n ih =>
    rw [Nat.succ_mul,add_comm,iterate_add_apply] at e
    have b₀ := b n (Nat.le_succ n)
    have p₀ : c ∉ f '' Renorm.disk := by
      simpa only [zero_mul,critical,id_eq] using h 0 (Nat.succ_pos _)
    obtain ⟨G,A,M,k,z⟩ := lift_one d p a m p₀ b₀ e
    have t : ∀ j < n, critical (j*q) c ∉ G '' Renorm.disk := by
      rintro j l ⟨w,v,j₀⟩
      apply h (j+1) (Nat.succ_lt_succ l)
      refine ⟨w,v,?_⟩
      rw [← z w v,j₀,← motion]
      simp
    obtain ⟨g,u,r,l,y⟩ := ih A M t (fun j l ↦ b j (l.trans (Nat.le_succ _))) k.symm
    exact ⟨g,u,r,l,fun x b ↦ by rw [Nat.succ_mul,add_comm,iterate_add_apply,y _ b,z _ b]⟩

end Induced

end
end MandelbrotArea.Periods.Surgery
