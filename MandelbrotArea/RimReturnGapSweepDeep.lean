module

public import MandelbrotArea.RimReturnGapSweepHole
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# One deep contact before every earlier visit at the scale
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem deep (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T δ : ℝ, 1 ≤ T ∧ 0 < δ ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B →
      ∃ R : ℝ, 4*‖critical n c‖ ≤ R ∧ R ≤ T*‖critical n c‖ ∧
        (∀ i ≤ n, δ*R ≤ |dist (critical i c) (critical n c)-R|) ∧
        ∀ j < n, ‖critical j c‖ ≤ C*‖critical n c‖ →
          ∃ m ≤ j, ∃ g v, Hit c n m R g v ∧ δ ≤ 1-‖v‖ := by
  obtain ⟨T,t,F⟩ := located b a
  have v : 0 < T+4 := by positivity
  obtain ⟨d,p,H⟩ := hole b (le_refl (1:ℝ)) v
  let δ := d/(2*(T+4))
  have θ : 0 < δ := by unfold δ;positivity
  refine ⟨2*(T+4),δ,by linarith only [t],θ,?_⟩
  intro c n s h
  have u := norm_pos_iff.mpr (s.no_center n)
  obtain ⟨R,y,z⟩ := H (x:=critical n c) s h (by rw [one_mul])
  have G (i) (m : i ≤ n) : δ*R ≤ |dist (critical i c) (critical n c)-R| := by
    apply le_trans _ (z i m).le
    apply (mul_le_mul_of_nonneg_left y.2 θ.le).trans
    rw [← mul_assoc]
    exact le_of_eq (by unfold δ;field_simp)
  refine ⟨R,by linarith only [y.1,show 0 ≤ T*‖critical n c‖ by positivity],y.2,G,?_⟩
  intro j l e
  obtain ⟨m,o,g,v,P⟩ := F s.exceptional_mem.2 h l e (R:=R) (by linarith only [y.1,u])
  refine ⟨m,o,g,v,P,?_⟩
  have X := G m P.prior.le
  rw [abs_of_neg (sub_neg.mpr P.interior),P.radius] at X
  apply le_of_mul_le_mul_right _ P.chart.pos
  linarith only [X]

public lemma depth_floor (s : c ∉ attracting) (a : Hit c n m R g v)
    (u : ‖critical n c‖ ≤ R) (_d : 0 < δ) (b : δ ≤ 1-‖v‖) :
    δ ≤ 64*R*‖dyn c m‖ := by
  have p := a.chart.pos
  have V : ball v δ ⊆ Renorm.disk := by
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith only [b]
  have A := a.chart.slope a.inside
  rw [a.reaches] at A
  change ‖dyn c m‖*‖deriv g v‖ = R at A
  by_contra! B
  have M : (4*R)^2 < δ*‖deriv g v‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c m))
    linarith only [mul_lt_mul_of_pos_right B p,congrArg (fun t : ℝ ↦ δ*t) A]
  apply s (mem_iUnion.mpr ⟨m+1,disk_attracts (z:=0) (r:=2*R) (R:=4*R)
    (by positivity) (by linarith only [p]) ?_⟩)
  intro z e
  have Q : quad c z ∈ ball (g v) (δ*‖deriv g v‖/4) := by
    rw [mem_ball,a.reaches,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp e).le 2).trans_lt M
  obtain ⟨w,l,E⟩ := koebe_quarter' (a.chart.ana.mono V) (a.chart.inj.mono V) Q
  rw [mem_closedBall,dist_zero_right,iterate_succ_apply,← E,a.chart.solves _ (V l)]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  linarith only [u,mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp (V l))]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
