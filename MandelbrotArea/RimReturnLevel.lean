module

public import MandelbrotArea.RimReturnTrace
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
# Entire level translates and stopped inverse sheets in thin annuli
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

/-- The same translate works for all points of a filled set. -/
public theorem Missing.level_trace (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (C : ℝ) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n U V R}, Level c (n+1) U V →
      IsGreatest (norm '' filled ((quad c)^[n+1]) U) R → R < δ →
      ∃ i > 0, Crossing c (filled ((quad c)^[n+1]) U) (n+1) i R A B C ε := by
  obtain ⟨δ,z,h⟩ := a.synchronized s t u one_pos C p
  refine ⟨δ,z,?_⟩
  intro n U V R L e y
  let S := filled ((quad c)^[n+1]) U
  have b : critical n c ∈ S := by
    rw [← zero_start]
    exact Level.advance L.critical
  have o := (norm_pos_iff.mpr (s.no_center n)).trans_le (e.2 (mem_image_of_mem _ b))
  have j : MapsTo ((quad c)^[n]) (quad c '' S) (closedBall 0 R) := by
    rintro _ ⟨w,l,rfl⟩
    rw [← iterate_succ_apply]
    exact mem_closedBall_zero_iff.mpr (e.2 (mem_image_of_mem _ (Level.advance l)))
  have v : c ∈ quad c '' S := ⟨0,L.critical,by simp [quad]⟩
  have d : ¬Narrow (quad c '' S) (1*R^2) := by
    obtain ⟨w,l,rfl⟩ := e.1
    intro W
    have q := W _ (mem_image_of_mem _ l) _ v
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,one_mul] at q
    exact lt_irrefl _ q
  obtain ⟨i,k,w,D,H⟩ := h o y
    (L.connected.2.image _ (Envelope.entire c 1).continuous.continuousOn) j v d
  refine ⟨i+1,Nat.succ_pos _,by omega,fun x m ↦ w _ (mem_image_of_mem _ m),?_,?_⟩
  · rw [iterate_succ,image_comp]
    exact D
  rintro (_|l) r m ⟨x,f,g⟩
  · omega
  rw [iterate_succ,image_comp]
  exact H _ (by omega) (by omega) ⟨_,mem_image_of_mem _ f,g⟩

/-- Each stopped branch, including the one through the original
critical pullback, has earlier images entirely in any fixed annulus. -/
public theorem Missing.stop_trace (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (p : 0 < τ) (k : τ ≤ 1/8) (l : 1 ≤ L)
    (C : ℝ) (y : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n S i d g}, Contraction.First c R τ n S → R < δ →
      Stop c S n i d g → R ≤ d → d ≤ L*R →
      ∃ j, Crossing c (g '' disk) i j d A B C ε := by
  have V := zero_lt_one.trans_le l
  obtain ⟨δ,z,h⟩ := a.synchronized s t u (show 0 < τ/L^2 by positivity) C y
  refine ⟨δ/L,by positivity,?_⟩
  intro R n S i d g f v b m o
  have e := f.pos.trans_le m
  have H : d < δ := o.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ V).mp v)
  apply h e H ((convex_ball (0:ℂ) 1).isPreconnected.image _ b.chart.source.ana.continuousOn)
    _ b.hit
  · obtain ⟨x,j,q⟩ := spread f k b.le
    intro E
    apply (E x (b.covers j) c b.hit).not_ge
    apply le_trans _ q.le
    calc
      _ ≤ τ/L^2 * (L*R)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ e.le o 2) (by positivity)
      _ = τ*R^2 := by field_simp
  rintro _ ⟨x,j,rfl⟩
  rw [b.chart.solves _ j]
  exact ball_subset_closedBall (maps e j)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
