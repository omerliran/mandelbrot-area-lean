module

public import MandelbrotArea.RimReturnExteriorRoots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# The central and intermediate charts cannot require a cut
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

public lemma avoids_earlier (h : Chart c R i f g) (p : j < i)
    (e : (quad c)^[j] x = 0) : x ∉ g '' disk := by
  rintro ⟨a,m,t⟩
  have u := h.slope m
  have d : mulAt c x i = 0 := Rigidity.precritical_zero p e
  rw [t,d,norm_zero,zero_mul] at u
  exact (norm_pos_iff.mpr (h.target.inj.deriv_ne_zero isOpen_ball m
    (h.target.ana _ m))).ne u

namespace Room
variable (H₁ : Room c n K r T)
include H₁

public lemma inside : ‖critical n c‖^2 ≤ r := by
  apply le_trans _ H₁.large
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith only [H₁.scale.one])

public lemma prior (j : i < n) : 500*(T*‖critical n c‖) ≤ ‖critical (i+(n+1)) c‖ := by
  rw [critical_eq (i+(n+1)),iterate_add_apply]
  apply H₁.land.prior j
  rw [mem_closedBall,iterate_succ_apply',quad,← critical_eq,dist_eq_norm,
    add_sub_cancel_right,norm_pow]
  exact H₁.inside

public lemma twice : ‖critical (n+(n+1)) c‖ ≤ (1+2*K)*‖critical n c‖ := by
  have v : dist ((quad c)^[n+1] c) c = ‖critical n c‖^2 := by
    rw [iterate_succ_apply',quad,← critical_eq,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have a := H₁.upper (x:=c) (by rw [dist_self];exact H₁.land.radius.le)
    (v.trans_le H₁.inside)
  rw [v,← iterate_add_apply,← critical_eq,← critical_eq,dist_eq_norm] at a
  linarith only [a,norm_sub_norm_le (critical (n+(n+1)) c) (critical n c),
    mul_le_mul_of_nonneg_right (H₁.scale.dyn.trans_le H₁.scale.upper)
      (norm_nonneg (critical n c))]

public lemma central (w : 1024*R+‖critical n c‖ < T*‖critical n c‖/4)
    (h : Chart c R n f g) (v₀ : v ∈ disk) (e : g v = c) (m : z ∈ disk) :
    dist (g z) c < r := by
  by_contra! j
  have p := H₁.land.radius
  obtain ⟨a,t,b⟩ := (convex_ball (0:ℂ) 1).isPreconnected.intermediate_value
    (f:=fun u ↦ dist (g u) c) v₀ m
    (by simp only [dist_eq_norm];exact (h.source.ana.continuousOn.sub continuousOn_const).norm)
    (show r ∈ Icc (dist (g v) c) (dist (g z) c) by rw [e,dist_self];exact ⟨p.le,j⟩)
  change dist (g a) c = r at b
  have d : (quad c)^[n] (g a) ∈
      ball ((quad c)^[n] c) (r*‖deriv ((quad c)^[n]) c‖/4) := by
    rw [mem_ball,h.solves a t,← critical_eq,(state c c n).2.deriv,dist_eq_norm]
    change _ < r*‖dyn c n‖/4
    rw [H₁.land.size]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add_left
      (mem_ball_zero_iff.mp (h.bound t)) _).trans w)
  have u : ball c r ⊆ ball c (64*r) := ball_subset_ball (by linarith only [p])
  obtain ⟨y,l,q⟩ := koebe_quarter' ((iterate_entire c n).mono (subset_univ _))
    ((H₁.land.injective le_rfl).mono u) d
  have k := H₁.land.injective le_rfl (u l) (mem_ball.mpr
    (by linarith only [b,p] : dist (g a) c < 64*r)) q
  rw [k,mem_ball,b] at l
  exact lt_irrefl _ l

end Room

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
