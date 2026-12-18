module

public import MandelbrotArea.SurgeryLastDiskInside
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The two small derivative products persist on the shorter orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}

public lemma chain (c x : ℂ) (g : j+1+k = n) :
    ‖deriv ((quad c)^[n]) x‖ =
      ‖deriv ((quad c)^[k]) ((quad c)^[j+1] x)‖ *
      (2*‖(quad c)^[j] x‖*‖deriv ((quad c)^[j]) x‖) := by
  rw [← g,Nat.add_comm,iterate_add,
    deriv_comp x (state c _ k).2.differentiableAt (state c x (j+1)).2.differentiableAt,
    norm_mul,(state c x (j+1)).2.deriv]
  congr 1
  change ‖mulAt c x (j+1)‖ = _
  rw [mulAt_step,norm_mul,norm_mul,Complex.norm_ofNat,(state c x j).2.deriv]
  rfl

public lemma offset (c x : ℂ) (j : ℕ) :
    dist ((quad c)^[j+1] x) c = ‖(quad c)^[j] x‖^2 := by
  rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]

public lemma Failure.products (h : Failure c x n r A) (s : c ∉ attracting) (a : 4096 ≤ A)
    (g : j+1+k = n) (z : 1 < ‖deriv ((quad c)^[j]) x‖^2*r^2) :
    A*‖(quad c)^[j] x‖*‖deriv ((quad c)^[k]) ((quad c)^[j+1] x)‖ < 1 ∧
    A*‖(quad c)^[k] ((quad c)^[j+1] x)‖*‖deriv ((quad c)^[k]) ((quad c)^[j+1] x)‖ < 1 := by
  have p := h.pos
  have b : 0 < A := by linarith only [a]
  have u : 1 < ‖deriv ((quad c)^[j]) x‖*r := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [one_pow,mul_pow]
  have v := h.toClear.lower s (show j < n by omega)
    (by linarith only [h.close,sq_nonneg r] : dist x c ≤ 300*r^2)
  have G : 1 ≤ 2*‖(quad c)^[j] x‖*‖deriv ((quad c)^[j]) x‖ := by
    linarith only [u,mul_le_mul_of_nonneg_right v (norm_nonneg (deriv ((quad c)^[j]) x))]
  have X := h.input
  have Y := h.output
  rw [chain c x g] at X Y
  constructor
  · linarith only [X,mul_le_mul_of_nonneg_right u.le
      (show 0 ≤ A*‖(quad c)^[j] x‖*‖deriv ((quad c)^[k]) ((quad c)^[j+1] x)‖ by positivity),
      show 0 ≤ A*‖(quad c)^[j] x‖*‖deriv ((quad c)^[k]) ((quad c)^[j+1] x)‖ by positivity]
  rw [← iterate_add_apply,Nat.add_comm k (j+1),g]
  linarith only [Y,mul_le_mul_of_nonneg_right G
    (show 0 ≤ A*‖(quad c)^[n] x‖*‖deriv ((quad c)^[k]) ((quad c)^[j+1] x)‖ by positivity)]

end LastDisk

end
end MandelbrotArea.Periods.Surgery
