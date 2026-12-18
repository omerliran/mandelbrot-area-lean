module

public import MandelbrotArea.RimReturnCrossing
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
# Annular crossings by each point of a small filled set and each stopped orbit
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

public theorem Missing.turn (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S R n}, IsPreconnected S → (0:ℂ) ∈ S →
      IsGreatest (norm '' S) R → 0 < R → R < δ → MapsTo ((quad c)^[n+1]) S S →
      ∀ x ∈ S, ∃ j, 0 < j ∧ j < n+1 ∧ A*R < ‖(quad c)^[j] x‖ ∧ ‖(quad c)^[j] x‖ < B*R := by
  obtain ⟨δ,z,h⟩ := a.crosses s t u one_pos 1
  refine ⟨δ,z,?_⟩
  intro S R n k o e p y m x b
  have j : MapsTo ((quad c)^[n]) (quad c '' S) (closedBall 0 R) := by
    rintro _ ⟨w,l,rfl⟩
    rw [← iterate_succ_apply]
    exact mem_closedBall_zero_iff.mpr (e.2 (mem_image_of_mem _ (m l)))
  have v : c ∈ quad c '' S := ⟨0,o,by simp [quad]⟩
  have d : ¬Narrow (quad c '' S) (1*R^2) := by
    obtain ⟨w,l,rfl⟩ := e.1
    intro W
    have q := W _ (mem_image_of_mem _ l) _ v
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,one_mul] at q
    exact lt_irrefl _ q
  have X := h p y (k.image _ (Envelope.entire c 1).continuous.continuousOn) j
    ⟨c,v,by rw [dist_self];positivity⟩ d (quad c x) (mem_image_of_mem _ b)
  obtain ⟨i,l,f⟩ := X
  exact ⟨i+1,Nat.succ_pos _,by omega,f⟩

public theorem Missing.level (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n U V R}, Level c (n+1) U V →
      IsGreatest (norm '' filled ((quad c)^[n+1]) U) R → R < δ →
      ∀ x ∈ filled ((quad c)^[n+1]) U, ∃ j, 0 < j ∧ j < n+1 ∧
        A*R < ‖(quad c)^[j] x‖ ∧ ‖(quad c)^[j] x‖ < B*R := by
  obtain ⟨δ,z,h⟩ := a.turn s t u
  refine ⟨δ,z,?_⟩
  intro n U V R L m v
  have b : critical n c ∈ filled ((quad c)^[n+1]) U := by
    rw [← zero_start]
    exact Level.advance L.critical
  have p := (norm_pos_iff.mpr (s.no_center n)).trans_le (m.2 (mem_image_of_mem _ b))
  exact h L.connected.2 L.critical m p v Level.advance

public theorem Missing.stop_crosses (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (p : 0 < τ) (k : τ ≤ 1/8) (l : 1 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n S i d g}, Contraction.First c R τ n S → R < δ →
      Stop c S n i d g → R ≤ d → d ≤ C*R →
      ∀ x ∈ g '' disk, ∃ j < i, A*d < ‖(quad c)^[j] x‖ ∧ ‖(quad c)^[j] x‖ < B*d := by
  have y := zero_lt_one.trans_le l
  obtain ⟨δ,z,h⟩ := a.crosses s t u (show 0 < τ/C^2 by positivity) 1
  refine ⟨δ/C,by positivity,?_⟩
  intro R n S i d g f v b m o
  have e := f.pos.trans_le m
  have H : d < δ := o.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ y).mp v)
  apply h e H ((convex_ball (0:ℂ) 1).isPreconnected.image _ b.chart.source.ana.continuousOn)
  · rintro _ ⟨x,j,rfl⟩
    rw [b.chart.solves _ j]
    exact ball_subset_closedBall (maps e j)
  · exact ⟨c,b.hit,by rw [dist_self];positivity⟩
  obtain ⟨x,j,q⟩ := spread f k b.le
  intro E
  apply (E x (b.covers j) c b.hit).not_ge
  apply le_trans _ q.le
  calc
    _ ≤ τ/C^2 * (C*R)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ e.le o 2) (by positivity)
    _ = τ*R^2 := by field_simp

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
