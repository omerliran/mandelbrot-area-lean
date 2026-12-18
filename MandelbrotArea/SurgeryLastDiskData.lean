module

public import MandelbrotArea.SurgeryPeakTubeDrop
public import MandelbrotArea.ChainDerivative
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
# A uniform-clearance disk at the final precritical level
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

@[expose] public def width : ℝ := 10^6*Span.scaleCost

public lemma width_large : 10^6 ≤ width := by
  unfold width
  linarith only [Span.scale_one]

public lemma width_one : 1 ≤ width := by linarith only [width_large]

public structure Clear (c : ℂ) (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  free : ∀ i < n, ∀ z, (quad c)^[i] z = 0 → width*r^2 < dist z c

public structure Failure (c x : ℂ) (n : ℕ) (r A : ℝ) : Prop extends Clear c n r where
  mark : ∃ y, (quad c)^[n] y = 0 ∧ dist y c ≤ r^2
  base : 1 < 32*r^2*‖dyn c n‖^2
  close : dist x c ≤ r^2
  input : A*r*‖deriv ((quad c)^[n]) x‖ < 1
  output : A*‖(quad c)^[n] x‖*‖deriv ((quad c)^[n]) x‖ < 1

public lemma Clear.strict (h : Clear c n r) (l : i < n) (t : dist z c ≤ 1000*r^2) :
    (quad c)^[i] z ≠ 0 := by
  intro q
  linarith only [h.free _ l _ q,t,mul_le_mul_of_nonneg_right width_large (sq_nonneg r),
    sq_nonneg r]

public lemma Clear.orbit (h : Clear c n r) (s : c ∉ attracting) (l : i < n) :
    64*r ≤ ‖critical i c‖ := by
  obtain ⟨z,⟨m,w,q⟩,e⟩ := Span.first_root s i
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (one_pos.trans_le Span.scale_one)
  have L := h.free _ (w.trans_lt l) _ q
  unfold width at L
  linarith only [L,e,mul_nonneg (zero_le_one.trans Span.scale_one) (sq_nonneg r)]

public lemma Clear.lower (h : Clear c n r) (s : c ∉ attracting)
    (l : i < n) (t : dist z c ≤ 300*r^2) :
    2*r ≤ ‖(quad c)^[i] z‖ := by
  have J : z ∈ PhaseTube.region c n 300 300 (r^2) := by
    refine ⟨t,?_⟩
    rintro w ⟨j,q,y⟩
    linarith only [dist_triangle_left w c z,h.free _ q _ y,t,
      mul_le_mul_of_nonneg_right width_large (sq_nonneg r),sq_nonneg r]
  have p := h.pos
  have G := earlier_lower (by norm_num : (0:ℝ) < 300) le_rfl (sq_pos_of_pos p)
    J (show 0 < 2*r by positivity) (fun j q ↦ by linarith only [h.orbit s q]) l
  simpa only [div_self (by norm_num : (300:ℝ) ≠ 0),one_mul] using G

end LastDisk

end
end MandelbrotArea.Periods.Surgery
