module

public import MandelbrotArea.ShrinkEverywhere
public import MandelbrotArea.JuliaInjectivity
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every infinitely renormalizable quadratic map has a recurrent critical point

A fixed lower bound on nonzero returns gives uniform shrinking.
Injectivity between the first and last steps of each quadratic-like
return then forces the first translate to shrink. This contradicts
the lower bound when applied to the critical value and its return.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public theorem shrinking_turn (h : Shrinking c) (e : interior (body c) = ∅) (p : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ U V, Level c q U V →
      ∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ < ε := by
  obtain ⟨N,l⟩ := eventually_atTop.mp (h.injective_shrinks e (sq_pos_of_pos p))
  filter_upwards [eventually_ge_atTop (N+1)] with q m U V s x v
  have k := tile_family s s.pos
  have a : Piece c (tile c q U 1) := ⟨k.finite,(tile_conn s 1).2,k.sub⟩
  have t : InjOn ((quad c)^[q-1]) (tile c q U 1) :=
    (tail_inj s.restriction one_pos s.pos).mono (image_mono (fun _ h ↦ h 0))
  have g := l (q-1) (by omega) _ a t _ ⟨x,v,rfl⟩ _ ⟨0,s.critical,rfl⟩
  simpa only [iterate_one,dist_eq_norm,quad,zero_pow (by decide : 2 ≠ 0),zero_add,
    add_sub_cancel_right,norm_pow,sq_lt_sq₀ (norm_nonneg _) p.le] using g

public theorem recurrent (h : InfiniteReturns c) (p : 0 < ε) :
    ∃ i, ‖critical i c‖ < ε := by
  by_contra! v
  obtain ⟨U,s⟩ := control h p v
  obtain ⟨q,⟨A,B,t⟩,l⟩ := ((infinite_iff.mp h).and_eventually
    (shrinking_turn s.shrinking s.no_interior p)).exists
  have e := l A B t _ (Level.advance t.critical)
  rw [← Nat.sub_add_cancel t.pos,zero_start] at e
  exact e.not_ge (v _)

public theorem often (h : InfiniteReturns c) (p : 0 < ε) :
    ∃ᶠ i in atTop, ‖critical i c‖ < ε := by
  refine frequently_atTop.mpr fun n ↦ ?_
  have w : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i < n, r < ‖critical i c‖ :=
    (eventually_all_finite (finite_Iio n)).mpr fun i _ ↦
      (eventually_lt_nhds (norm_pos_iff.mpr (h.no_center i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,t,u,a⟩ := (w.and ((eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds |>.and
    self_mem_nhdsWithin)).exists
  obtain ⟨i,l⟩ := recurrent h (show 0 < r from a)
  exact ⟨i,le_of_not_gt fun m ↦ l.not_ge (t _ m).le,l.trans u⟩

public theorem on_julia (h : InfiniteReturns c) : (0:ℂ) ∈ frontier (body c) := by
  refine ⟨subset_closure (origin h.exceptional_mem.1),fun a ↦ ?_⟩
  obtain ⟨r,p,l⟩ := Metric.isOpen_iff.mp isOpen_interior _ a
  obtain ⟨i,k⟩ := recurrent h p
  obtain ⟨q,b,U,V,s⟩ := frequently_atTop.mp (infinite_iff.mp h) (i+2)
  exact separated_hits h s (convex_ball _ _).isPreconnected l
    ⟨0,mem_ball_self p,0,s.pos,by rw [tile_zero]; exact s.critical⟩
    (mem_ball_self p) (i:=i+1) (by rw [point,zero_start,mem_ball_zero_iff]; exact k)
    (by omega) (by omega)

end
end MandelbrotArea.Periods.Renorm.Recurrence
