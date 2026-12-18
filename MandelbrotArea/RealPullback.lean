module

public import MandelbrotArea.RealDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Holomorphic pullback on the whole round disk

A real collar of phase i supplies a single-valued inverse of the
preceding i-1 iterates. The critical value is sent back to c. The
inverse is defined over a round disk with the given real diameter.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

open Doubling

variable {c x A B L R : ℝ} {q i : ℕ} {z : ℂ}

public lemma round_shift (h : z ∈ round (A+c) (B+c)) :
    z-(c:ℂ) ∈ round A B := by
  rw [Doubling.round,mem_ball,dist_eq_norm] at h ⊢
  rw [show z-(c:ℂ)-↑((A+B)/2)=z-↑((A+c+(B+c))/2) by push_cast; ring]
  rwa [show B-A=B+c-(A+c) by ring]

public lemma Lifts.inverse (h : Lifts c L R A B) (p : L < x) (t : x < R) :
    ∃ g : ℂ → ℂ, g (realMap c x) = x ∧
      ∀ w ∈ round A B, g w ∈ round L R ∧ quad (c:ℂ) (g w) = w ∧ AnalyticAt ℂ g w := by
  rcases h with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
  · refine ⟨fun w ↦ rightRoot (w-(c:ℂ)),?_,fun w hw ↦ ?_⟩
    · simp only [realMap,Complex.ofReal_add,Complex.ofReal_pow,add_sub_cancel_right]
      exact right_square (by simpa using a.trans_lt p)
    · obtain ⟨u,v,d⟩ := root_map_closed a (p.trans t) (round_shift hw)
      exact ⟨u,by rw [quad,v,sub_add_cancel],d.comp_of_eq (show AnalyticAt ℂ (fun z : ℂ ↦ z-(c:ℂ)) w from
        analyticAt_id.sub analyticAt_const) rfl⟩
  · refine ⟨fun w ↦ -rightRoot (w-(c:ℂ)),?_,fun w hw ↦ ?_⟩
    · have b : 0 < (-(x:ℂ)).re := by simpa using neg_pos.mpr (t.trans_le a)
      simp only [realMap,Complex.ofReal_add,Complex.ofReal_pow,add_sub_cancel_right]
      rw [← neg_sq (x:ℂ),right_square b,neg_neg]
    · have j : w-(c:ℂ) ∈ round ((-R)^2) ((-L)^2) := by
        rw [neg_sq,neg_sq]; exact round_shift hw
      obtain ⟨u,v,d⟩ := root_map_closed (neg_nonneg.mpr a) (neg_lt_neg (p.trans t)) j
      exact ⟨round_neg u,by rw [quad,neg_sq,v,sub_add_cancel],
        (d.comp_of_eq (show AnalyticAt ℂ (fun z : ℂ ↦ z-(c:ℂ)) w from
        analyticAt_id.sub analyticAt_const) rfl).neg⟩

namespace Track
variable (r : Track c q)
include r

public theorem univalent (p : 0 < i) (u : i ≤ q) (h : Collar c q i A B) :
    ∃ g : ℂ → ℂ, g (Q c i) = c ∧ ∀ z ∈ round A B,
      (quad (c:ℂ))^[i-1] (g z) = z ∧ AnalyticAt ℂ g z := by
  induction i,p using Nat.le_induction generalizing A B with
  | base =>
    exact ⟨id,by simp [Q,quad],fun _ _ ↦ ⟨rfl,analyticAt_id⟩⟩
  | succ i p ih =>
    obtain ⟨L,R,b,v⟩ := h.pull r p u
    have k := b.contains (in_first _ _ _)
    obtain ⟨g,gv,gd⟩ := v.inverse k.1 k.2
    obtain ⟨f,fv,fd⟩ := ih (Nat.le_of_succ_le u) b
    refine ⟨f ∘ g,?_,fun z hz ↦ ?_⟩
    · rw [Q_next,comp_apply,show Q c i ^2+c = realMap c (Q c i) from rfl,gv,fv]
    · obtain ⟨j,y,t⟩ := gd z hz
      obtain ⟨k1,k2⟩ := fd (g z) j
      refine ⟨?_,k2.comp t⟩
      rw [Nat.add_sub_cancel,← Nat.sub_add_cancel p,iterate_succ_apply',comp_apply,k1,y]

public theorem inverse (a : 1 < x) (b : ∀ i, 0 < i → i < q → x*|Q c q| ≤ far c q i) :
    ∃ g : ℂ → ℂ, g (Q c q) = c ∧ ∀ z ∈ ball (0:ℂ) (x*|Q c q|),
      (quad (c:ℂ))^[q-1] (g z) = z ∧ AnalyticAt ℂ g z := by
  simpa only [round_center] using r.univalent r.pos le_rfl (r.symmetric a b)

end Track

namespace Row
variable (r : Row c q)
include r

public theorem inverse (a : 1 < x) (b : ∀ i, 0 < i → i < q → x*|Q c q| ≤ far c q i) :
    ∃ g : ℂ → ℂ, g (Q c q) = c ∧ ∀ z ∈ ball (0:ℂ) (x*|Q c q|),
      (quad (c:ℂ))^[q-1] (g z) = z ∧ AnalyticAt ℂ g z := by
  exact r.track.inverse a b

public theorem inverse_uniform :
    ∃ g : ℂ → ℂ, g (Q c q) = c ∧ ∀ z ∈ ball (0:ℂ) (23/20*|Q c q|),
      (quad (c:ℂ))^[q-1] (g z) = z ∧ AnalyticAt ℂ g z :=
  r.inverse (by norm_num) (fun _ ↦ r.padded)

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
