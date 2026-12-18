module

public import MandelbrotArea.RimReturnGapBranchesLocal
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
# A localized obstruction with a short prefix and a complementary visit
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

public structure Local (c : ℂ) (n m i : ℕ) (T η ε : ℝ) : Prop extends Split c n m i T η where
  cap : ‖dyn c (m+1)‖ ≤ ε
  lift : ∃ R g v, ContactsAtScale.Hit c n m R g v ∧ η*‖critical n c‖ ≤ R ∧
    R ≤ ε*‖critical n c‖ ∧ η ≤ 1-‖v‖

public lemma assemble (s : InfiniteReturns c) (H : Base c n (α*‖critical n c‖)) (a : 0 < α)
    (A : ContactsAtScale.Hit c n m R g v) (d : 0 < δ) (o : δ ≤ 1-‖v‖)
    (b : β ≤ 1) (x : δ*‖critical n c‖ ≤ R) (y : R ≤ β*‖critical n c‖)
    (B : β ≤ ε) (z : 256*β ≤ α^2*ε) (l : i+1 = n-m)
    (u : η ≤ δ) (w : 32*η ≤ α*δ^2) (j : 256*η ≤ α^2*δ^3) (k : 256*η ≤ δ^3)
    (t : 2 ≤ T) (h : 32 ≤ δ^3*T) : Local c n m i T η ε := by
  obtain ⟨D,F,G,Y⟩ := slopes s H a A d o b x y
  have p := norm_pos_iff.mpr (s.no_center n)
  have e := y.trans (mul_le_of_le_one_left p.le b)
  obtain ⟨M,N,Z⟩ := reflected s A d o e l D (α:=α) (by linarith only [F,b])
  refine ⟨⟨l,A.prior,?_,by linarith only [w,G],?_,?_,?_⟩,
    le_of_mul_le_mul_left (Y.trans z) (sq_pos_of_pos a),R,g,v,A,
    (mul_le_mul_of_nonneg_right u p.le).trans x,y.trans (mul_le_mul_of_nonneg_right B p.le),u.trans o⟩
  · have W := dist_triangle (critical m c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at W
    linarith only [W,A.interior,e,mul_le_mul_of_nonneg_right t p.le]
  · apply le_of_mul_le_mul_left _ (show 0 < δ^3 by positivity)
    linarith only [Z,mul_le_mul_of_nonneg_right h p.le]
  · linarith only [M,mul_le_mul_of_nonneg_right j (norm_nonneg (dyn c (n+1)))]
  linarith only [N,mul_le_mul_of_nonneg_right k (norm_nonneg (dyn c (i+1)))]

public theorem matched (b : 1 ≤ B) (e : 0 < ε) :
    ∃ T η : ℝ, 1 ≤ T ∧ 0 < η ∧ ∀ q : ℕ, 0 < q → ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B → ‖dyn c (n+1)‖ ≤ θ →
        ∃ m i : ℕ, q*(m+1) < n+1 ∧ Local c n m i T η ε := by
  obtain ⟨α,a,_,H⟩ := base b
  let β := min (min 1 ε) (α^2*ε/256)
  have p : 0 < β := by unfold β;positivity
  have u : β ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have f : β ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have z : 256*β ≤ α^2*ε := by
    linarith only [show β ≤ α^2*ε/256 from min_le_right _ _]
  obtain ⟨d,w,G⟩ := hole b (le_refl (1:ℝ)) (half_pos p)
  let δ := min (β/2) d
  have g : 0 < δ := by unfold δ;positivity
  let η := min (min δ (α*δ^2/32)) (min (α^2*δ^3/256) (δ^3/256))
  have h : 0 < η := by unfold η;positivity
  let T := max 2 (32/δ^3)
  have t : 2 ≤ T := le_max_left _ _
  have v : 32 ≤ δ^3*T := (div_le_iff₀' (by positivity)).mp (le_max_right _ _)
  refine ⟨T,η,by linarith only [t],h,?_⟩
  intro q q₀
  obtain ⟨θ,r,F⟩ := encounter b le_rfl q₀ (half_pos p)
  refine ⟨θ,r,?_⟩
  intro c n S P D
  obtain ⟨R,O,J⟩ := G (x:=critical n c) S P (by rw [one_mul])
  obtain ⟨m,l,Y,Q,V,A⟩ := F S P le_rfl (by rw [one_mul]) D O.1
  have X := norm_pos_iff.mpr (S.no_center n)
  have Z : R ≤ β*‖critical n c‖ := by linarith only [O.2]
  have B : δ ≤ 1-‖V‖ := by
    have N := J m l.le
    rw [abs_of_neg (sub_neg.mpr A.interior),A.radius] at N
    have M := Z.trans (mul_le_of_le_one_left X.le u)
    apply le_of_mul_le_mul_right _ A.chart.pos
    linarith only [N,mul_le_mul_of_nonneg_left M g.le,
      mul_le_mul_of_nonneg_right (show δ ≤ d from min_le_right _ _) X.le]
  refine ⟨m,n-m-1,Y,assemble S (H S.exceptional_mem.2 P) a A g B u
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) X.le).trans O.1) Z f z (by omega)
    ((min_le_left _ _).trans (min_le_left _ _)) ?_ ?_ ?_ t v⟩
  · linarith only [show η ≤ α*δ^2/32 from (min_le_left _ _).trans (min_le_right _ _)]
  · linarith only [show η ≤ α^2*δ^3/256 from (min_le_right _ _).trans (min_le_left _ _)]
  linarith only [show η ≤ δ^3/256 from (min_le_right _ _).trans (min_le_right _ _)]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
