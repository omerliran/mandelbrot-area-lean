module

public import MandelbrotArea.RimReturnGapSweepFinite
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
# Orbit positions carried by one univalent inverse branch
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

@[expose] public def Carried (c : ℂ) (g : ℂ → ℂ) (m i : ℕ) :=
  m ≤ i ∧ ∃ v ∈ Renorm.disk, g v = critical (i-m) c

public lemma Carried.propagate (h : Carried c g m i)
    (G : Expansion.Pullback c x m R g) (A : Hit c i j r f u)
    (p : dist (critical j c) x < R) : Carried c g m j := by
  obtain ⟨l,v,w,d⟩ := h
  have b := A.prior
  have k : m ≤ j := by
    by_contra! q
    apply p.not_ge (A.excludes q G origin w ?_)
    rw [A.base,d,critical_eq,critical_eq,← iterate_add_apply,show m-j+(i-m)=i-j by omega]
  have U := Backward.through A.chart k
  have e : ((quad c)^[j-m] ∘ f) 0 = g v := by
    rw [comp_apply,A.base,d,critical_eq,critical_eq,← iterate_add_apply,show j-m+(i-j)=i-m by omega]
  have H : (quad c)^[m] (((quad c)^[j-m] ∘ f) u) ∈ ball x R := by
    rw [comp_apply,A.reaches,← iterate_add_apply,Nat.add_sub_of_le k,← critical_eq]
    exact mem_ball.mpr p
  obtain ⟨t,z,y,_⟩ := lens_value U G origin w e A.inside H
  exact ⟨k,t,z,by rw [y,comp_apply,A.reaches,← critical_eq]⟩

public lemma Carried.recenter (h : Carried c g m i)
    (G : Expansion.Pullback c x m R g) (p : 0 < r)
    (a : dist (critical i c) x+r ≤ R) (l : j ≤ i) (e : i-j ≤ m) :
    Backward.Inverse c (critical i c) (critical j c) (i-j) r := by
  obtain ⟨k,v,w,b⟩ := h
  let F := fun t : ℂ ↦ critical i c+(r:ℂ)*t
  let φ := coord x R ∘ F
  have J (t) (u : t ∈ Renorm.disk) : φ t ∈ Renorm.disk := by
    apply coord_inside G.pos
    rw [mem_ball]
    have y : dist (F t) (critical i c) < r := by
      rw [dist_eq_norm]
      unfold F
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
      exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp u)
    linarith only [y,a,dist_triangle (F t) (critical i c) x]
  have D : φ 0 = v := by
    have V := (coord_at G w).2
    rw [b,critical_eq,← iterate_add_apply,Nat.add_sub_of_le k,← critical_eq] at V
    rw [show φ 0 = coord x R (critical i c) by simp [φ,F]]
    exact V
  have A := Backward.through G e
  refine ⟨((quad c)^[m-(i-j)] ∘ g) ∘ φ,⟨p,?_,?_⟩,?_⟩
  · intro t u
    have y : AnalyticAt ℂ φ t := (AnalyticAt.sub
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) analyticAt_const).div_const
    exact (A.ana _ (J _ u)).comp y
  · intro t u
    rw [comp_apply,A.solves _ (J _ u),show φ t = (F t-x)/(R:ℂ) by rfl,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr G.pos.ne'),add_sub_cancel]
  rw [comp_apply,D,comp_apply,b,critical_eq,← iterate_add_apply,
    show m-(i-j)+(i-m)=j by omega,← critical_eq]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
