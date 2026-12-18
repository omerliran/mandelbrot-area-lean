module

public import MandelbrotArea.RimReturnStopGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Critical returns early in the pullback period
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

/-- Uniformly in all sufficiently small wide pullbacks, any prescribed
annulus outside the target is hit by the critical orbit in an arbitrarily
small initial fraction of the period. -/
public theorem Missing.wide_early (h : Missing c) (s : InfiniteReturns c)
    (p : 0 < τ) (b : τ ≤ 1/8) (o : 1 < A) (u : A < B) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S n}, 0 < R → R < δ → Wide c R τ n S →
      ∃ i, N*(i+1) < n ∧ A*R < ‖critical i c‖ ∧ ‖critical i c‖ < B*R := by
  obtain ⟨C,v,y⟩ := exists_between u
  obtain ⟨δ,x,e⟩ := h.growth s p b (o.trans v) y 1
  obtain ⟨η,z,w⟩ := h.growth s p b o v N
  refine ⟨min δ η,lt_min x z,?_⟩
  intro R S n t d l
  obtain ⟨m,q,T,r⟩ := first_of_wide t p l
  have A₁ : R ≤ A*R := le_mul_of_one_le_left t.le o.le
  have C₁ := A₁.trans (mul_le_mul_of_nonneg_right v.le t.le)
  have B₁ := C₁.trans (mul_le_mul_of_nonneg_right y.le t.le)
  obtain ⟨i,G,I⟩ := stop r B₁
  obtain ⟨j,F,J⟩ := stop r C₁
  obtain ⟨k,H,Q⟩ := stop r A₁
  have f := e r (lt_min_iff.mp d).1 I J
  rw [one_mul] at f
  have a := w r (lt_min_iff.mp d).2 J Q
  refine ⟨i,(Nat.mul_le_mul_left N f).trans_lt (a.trans_le (Q.le.trans q)),?_,I.position r B₁⟩
  exact (mul_lt_mul_of_pos_right v t).trans_le
    (le_of_not_gt (fun h₀ ↦ f.not_ge ((I.order J r B₁ C₁).mpr h₀)))

/-- Consequence for the filled set of each quadratic-like level. -/
public theorem Missing.level_early (h : Missing c) (s : InfiniteReturns c)
    (o : 1 < A) (u : A < B) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n U V R}, Level c (n+1) U V →
      IsGreatest (norm '' filled ((quad c)^[n+1]) U) R → R < δ →
      ∃ i > 0, N*i < n ∧ A*R < ‖(quad c)^[i] 0‖ ∧ ‖(quad c)^[i] 0‖ < B*R := by
  obtain ⟨D,v,y⟩ := exists_between o
  have b := zero_lt_one.trans v
  have p : 0 < 1/(8*D^2) := by positivity
  have t : 1/(8*D^2) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ v.le)
  obtain ⟨δ,z,w⟩ := h.wide_early s p t ((one_lt_div b).mpr y)
    ((div_lt_div_iff_of_pos_right b).mpr u) N
  refine ⟨δ/D,by positivity,?_⟩
  intro n U V R L e q
  let S := filled ((quad c)^[n+1]) U
  have j : critical n c ∈ S := by
    rw [← zero_start]
    exact Level.advance L.critical
  have a := (norm_pos_iff.mpr (s.no_center n)).trans_le (e.2 (mem_image_of_mem _ j))
  have k : Wide c (D*R) (1/(8*D^2)) n (quad c '' S) := by
    refine ⟨L.connected.2.image _ (Envelope.entire c 1).continuous.continuousOn,
      ⟨0,L.critical,by simp [quad]⟩,?_,?_⟩
    · rintro _ ⟨x,l,rfl⟩
      rw [← iterate_succ_apply]
      exact mem_ball_zero_iff.mpr ((e.2 (mem_image_of_mem _ (Level.advance l))).trans_lt
        (lt_mul_of_one_lt_left a v))
    obtain ⟨x,l,r⟩ := e.1
    refine ⟨quad c x,mem_image_of_mem _ l,?_⟩
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,r]
    field_simp
    norm_num
  obtain ⟨i,f,g,d⟩ := w (mul_pos b a) ((lt_div_iff₀' b).mp q) k
  rw [← mul_assoc,div_mul_cancel₀ _ b.ne'] at g d
  exact ⟨i+1,Nat.succ_pos _,f,by rw [zero_start];exact g,by rw [zero_start];exact d⟩

/-- An annulus missed during any fixed initial fraction of the period
on arbitrarily small levels rules out the missing-landing alternative. -/
public theorem coverage_of_early_gap (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (o : 1 < A) (u : A < B) (N : ℕ)
    (y : ∀ δ : ℝ, 0 < δ → ∃ n U V R, Level c (n+1) U V ∧
      IsGreatest (norm '' filled ((quad c)^[n+1]) U) R ∧ R < δ ∧
      ∀ i > 0, N*i < n → ‖(quad c)^[i] 0‖ ≤ A*R ∨ B*R ≤ ‖(quad c)^[i] 0‖) :
    Ample c := by
  by_contra a
  have m := (failure_cases s a).resolve_left h
  obtain ⟨δ,v,k⟩ := m.level_early s o u N
  obtain ⟨n,U,V,R,L,e,z,w⟩ := y δ v
  obtain ⟨i,b,d,x,q⟩ := k L e z
  exact (w i b d).elim x.not_ge q.not_ge

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
