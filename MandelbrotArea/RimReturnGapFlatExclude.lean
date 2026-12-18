module

public import MandelbrotArea.RimReturnGapFlatBound
import Mathlib.Analysis.Complex.Schwarz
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
# Exclusion of interior centers in a marked parameter disk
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma radial (e : Exposed c k R r Y i (B*K)) (v : clear c R k) (g : Pull c R k Y)
    (o : 0 < R) (b : 0 < B) (m : Tracks c (Y c) k K) : Radial c k i B := by
  obtain ⟨d,j⟩ := m i e.1
  intro l z u w
  rcases e.annulus v g o u w with t|t
  · right
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ K from nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans j) (norm_pos_iff.mpr (v _ (mem_ball_self o) _ e.1)))
    linarith only [j,t]
  left
  linarith only [t,mul_le_mul_of_nonneg_left d b.le]

public theorem exclude (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ A) (t : 1 ≤ B) (y : 1 ≤ K) (η : ℝ) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L R D : ℝ} {Y : ℂ → ℂ} {a : ℂ},
      Scene c n k L η A R Y → Tracks c (Y c) k K →
      0 < D → R ≤ B*D → dist a c + 3*D ≤ R → critical k a ≠ 0 := by
  obtain ⟨T,u,N,G⟩ := bounded b t η
  obtain ⟨C,j,H⟩ := RootRing.rate
  let M := max (max C (1+512*T^2)) (max (scaleCost*T) (K*T))
  have U : max C (1+512*T^2) ≤ M := le_max_left _ _
  have V : max (scaleCost*T) (K*T) ≤ M := le_max_right _ _
  have z := (le_max_left _ _).trans U
  have o : 1 ≤ M := by linarith only [j,z]
  have w : 512*T^2 < M := by linarith only [(le_max_right _ _).trans U]
  filter_upwards [exposed s f b t (one_le_mul_of_one_le_of_one_le o y) N] with k F
  intro n L R D Y a h W p v l e
  have P : 0 < R := by linarith only [dist_nonneg (x:=a) (y:=c),p,l]
  obtain ⟨I,m,X⟩ := F h.guided h.mark h.free h.pull p (r:=R-2*D)
    (by linarith only [p]) (by linarith only [v,p]) (by linarith only [l]) e
  apply m.not_ge
  refine G s h p (r:=R-D) (ρ:=R-2*D) (by linarith) (by linarith only [v,p])
    (by linarith) ?_
  intro i g
  have E := X _ g
  refine ⟨E.1,?_,E.2.1⟩
  exact H.suffix z u w ((le_max_left _ _).trans V) ((le_max_right _ _).trans V)
    s.exceptional_mem.2 (no_short s k) h.mark.root W y
    (radial E h.free h.pull P (one_pos.trans_le o) W)

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
