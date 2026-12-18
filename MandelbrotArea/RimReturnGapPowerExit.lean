module

public import MandelbrotArea.RimReturnGapPowerRank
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
# A full inverse disk at a contact at least one depth before the minimum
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

namespace Power
variable {u₀ b₁ γ : ℝ}

public theorem contact_full (s : InfiniteReturns c) (u : 0 < n) (e : 16*‖dyn c n‖ ≤ 1) :
    ∃ m < n, ‖dyn c m‖ ≤ 8*‖dyn c n‖ ∧
      dist (critical m c) (critical n c) ≤ 8*‖dyn c n‖*dist (critical n c) c ∧
      Backward.Inverse c (critical n c) c n (dist (critical m c) (critical n c)) ∧
      ∃ R g v, ContactsAtScale.Hit c n m R g v := by
  let R := 4*‖c‖*‖dyn c n‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical n c) c n R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope u
    linarith only [Z]
  have S := no_short s n
  obtain ⟨m,l,D,f,g,v,_,Q,w,q,z,Y,b⟩ := obstruction S p₀ F
  have U := stop_distance Q q z
  have N := slope_compare S ⟨f,Y,b⟩ l one_pos le_rfl (by rw [U];simp)
  norm_num at N
  refine ⟨m,l,N,?_,by rw [U];exact ⟨f,Y,b⟩,D,g,v,l,Q,w,q,z⟩
  rw [U,← chart_size Y b]
  linarith only [mul_le_mul_of_nonneg_left (short_radius S e Y b) (norm_nonneg (dyn c n))]

namespace Record
variable {N : ℕ}

public structure Exit (c : ℂ) (g : ℂ → ℂ) (m n i j : ℕ) (K L : ℝ) : Prop where
  inner : Near c g m n i K L
  drop : j < i
  hit : Carried c g m j
  gap : j+m ≤ n
  slope : ‖dyn c j‖ ≤ 8*‖dyn c i‖
  pos : 0 < dist (critical j c) (critical i c)
  step : dist (critical j c) (critical i c) ≤ K*‖dyn c n‖*L^2
  near : dist (critical j c) (critical n c) ≤ K*‖dyn c n‖*L^2
  full : Backward.Inverse c (critical i c) c i (dist (critical j c) (critical i c))

public lemma carry (M : Record c x g k m n L R K T ρ) (w : Near c g m n i K L)
    (h : Hit c i j r f u) (y : dist (critical j c) (critical i c) ≤ ρ*L^2) :
    Carried c g m j := by
  apply w.site.propagate M.chart h
  linarith only [M.margin w.near,dist_triangle (critical j c) (critical i c) x,y,
    mul_pos M.pos (sq_pos_of_pos M.scale)]

public theorem exit (M : Record c x g k m n L R K T ρ) (Y : Controlled c g m n K L N)
    (z : (2*N+1)*(64*(T+2)) ≤ K) :
    ∃ i j, Exit c g m n i j K L := by
  have t := M.bound
  have p : 0 < 64*(T+2) := by positivity
  obtain ⟨i,W,A⟩ := M.gap Y p z
  have b := M.upper W
  have l : 16*‖dyn c i‖ ≤ 1 := by
    linarith only [b,M.small M.trivial,M.cap,norm_nonneg (dyn c n),
      mul_le_mul_of_nonneg_right M.large (norm_nonneg (dyn c n))]
  obtain ⟨j,d,y,q,r,R',f,v,h⟩ := contact_full M.returns (M.depth.trans_le W.site.1) l
  have u : dist (critical j c) (critical i c) ≤ 64*(T+2)*‖dyn c n‖*L^2 := by
    linarith only [q,
      mul_le_mul_of_nonneg_left (M.range W.near) (norm_nonneg (dyn c i)),
      mul_le_mul_of_nonneg_right b (show 0 ≤ (T+2)*L^2 by positivity)]
  have e : dist (critical j c) (critical i c) ≤ K*‖dyn c n‖*L^2 := by
    have v₀ : 64*(T+2) ≤ K := by
      linarith only [z,mul_nonneg (Nat.cast_nonneg N) p.le]
    exact u.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right v₀ (norm_nonneg _)) (sq_nonneg L))
  have a := M.carry W h (e.trans (mul_le_mul_of_nonneg_right M.tiny (sq_nonneg L)))
  obtain ⟨o,J⟩ := A j d a u
  refine ⟨i,j,W,d,a,o,y,?_,e,J,r⟩
  obtain ⟨_,Q,_⟩ := r
  exact Q.pos

end Record

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
