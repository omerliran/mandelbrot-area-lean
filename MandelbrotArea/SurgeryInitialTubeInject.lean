module

public import MandelbrotArea.SurgeryInitialTubeSpeed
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
# Injectivity at the end of every thick early-root-free path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InitialTube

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

public theorem injective (N : ℕ) (b : 1 ≤ K) (A : ℝ) (a : 1 ≤ B)
    (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {c x : ℂ} {n m : ℕ} {d : ℝ}, Start c n m d K A B →
      c ∉ attracting → n ≤ N*m → x ≠ c →
      Growth.Crossing (PhaseTube.region c n T η d) ((η/2)/8*d) c x →
      InjOn ((quad c)^[n]) (ball x (d/M)) := by
  obtain ⟨C,v,F⟩ := derivative N b A a (show 1 ≤ T+1 by linarith only [t]) (half_pos q)
    (by linarith only [r])
  let M := max C (16/η)
  have u : 1 ≤ M := v.trans (le_max_left _ _)
  have a := one_pos.trans_le u
  refine ⟨M,u,?_⟩
  intro c x n m d h s D e g
  have o := h.pos
  have Z : PhaseTube.region c n T η d ⊆ PhaseTube.region c n (T+1) (η/2) d :=
    fun z m ↦ PhaseTube.enlarge r o m (by rw [dist_self];positivity)
  have A := Z (PhaseTube.inside g.reverse e.symm)
  have E := PhaseTube.inside g e
  have δ : d/M ≤ η/2/8*d := by
    have X := (div_le_iff₀ q).mp (show 16/η ≤ M from le_max_right _ _)
    rw [div_le_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_right X o.le]
  have L (z) (l : z ∈ ball x (d/M)) : z ∈ PhaseTube.region c n (T+1) (η/2) d :=
    PhaseTube.enlarge r o E (by linarith only [mem_ball.mp l,δ,mul_pos q o])
  apply inject_slow (div_pos o a) (fun _ j z l ↦ PhaseTube.free o (half_pos q) (L z l) j)
  intro i j z l
  have P : Growth.Crossing (PhaseTube.region c n (T+1) (η/2) d) (η/2/8*d) c z :=
    fun p r u ↦ u x (Z E) z (L z l)
      ((dist_comm x z).trans_le ((mem_ball.mp l).le.trans δ)) (g.mono Z p r u)
  rw [div_mul_eq_mul_div,div_le_iff₀ a,one_mul]
  exact (F h s D j A (L z l) P).trans (le_max_left _ _)

end InitialTube

end
end MandelbrotArea.Periods.Surgery
