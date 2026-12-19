module

public import MandelbrotArea.SurgeryFlightCutWitness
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
# A zero-mass test for the actual parameter derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b b' : ℕ → ℂ} {d θ η ρ : ℝ}
open Ramified.Landing.FullPull.Gap
open QuadTransfer.Bands.Test (Budget)
variable {μ ν ι γ : ℝ}
open QuadTransfer.Bands.Test
variable {X : ℝ}
variable {F G : ℂ → ℂ}
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {M₀ : ℂ} {T : ℝ}

/-- Effective cost of testing an earlier prefix at the scale of the terminal return. -/
@[expose] public def cost (c : ℂ) (i : ℕ) (t : ℝ) :=
  48*π + 4*π*Real.log (4*‖critical i c‖/t) +
    2*π*Real.log (20*‖critical i c‖/(t^2*‖dyn c i‖))

public lemma earlier (Ω : Source c k r R A B δ) (p : 0 < μ) (u : 128*μ*A ≤ 1) (l : i ≤ k)
    (g : Chain c i b) :
    Budget c (rate c i) (adjusted c i (μ*r) b) (cost c i (μ*r)) := by
  have m : μ*r ≤ ‖critical i c‖ := by
    have j : A*μ ≤ 1 := by
      have a := one_pos.trans_le Ω.norm
      linarith only [u,mul_pos p a]
    linarith only [mul_le_mul_of_nonneg_left (Ω.earlier i l) p.le,
      mul_le_mul_of_nonneg_right j (norm_nonneg (critical i c))]
  rw [Prefix.rate_eq g]
  exact (window Ω p u).budget l m g

/-- A partner with the same scaled parameter term gives a witness for the
unadjusted difference, even when earlier critical values lie close to the
terminal one. Both coefficient chains may depend on the test radius. -/
public theorem partner (a₀ : 1 ≤ A) (b₀ : 1 ≤ B) (d : 0 < δ) (p : 0 < η) (u : η ≤ 1) :
    ∃ θ μ : ℝ, 0 < θ ∧ 0 < μ ∧ 128*μ*A ≤ 1 ∧
      ∀ {c x a M₀ : ℂ} {k : ℕ} {r R : ℝ} {b : ℕ → ℂ} {F G : ℂ → ℂ} {X ε : ℝ},
      Source c k r R A B δ → η ≤ ‖x‖ → ‖x‖+η ≤ 1/(128*A) → Chain c k b →
      Budget c M₀ F X → (∀ z, Bare c k (μ*r) z → F z = G z) → rate c k = a*M₀ →
      4*(cap μ δ+‖a‖*X) < θ^2*π*ε →
      ∃ z ∈ ball x η, Flight.deficit
       (critical k c^2*(form c k b (critical k c*z)-a*G (critical k c*z)))
       (critical k c^2*((mulAt c (critical k c*z) (k+1))^2*
         (form c k b ((quad c)^[k+1] (critical k c*z))-a*G ((quad c)^[k+1] (critical k c*z))))) < ε := by
  obtain ⟨θ,μ,y,m,l,H⟩ := FlightCut.witness a₀ b₀ d p u
  refine ⟨θ,μ,y,m,l,?_⟩
  intro c x a M₀ k r R b F G X ε Ω v w g h e f j
  have Q := (FlightCut.budget Ω m l d g).subtract h a
  rw [← Prefix.rate_eq g,f,sub_self] at Q
  apply H (G:=fun z ↦ form c k b z-a*G z) Ω v w Q _ j
  intro z t
  rw [t.eq (window Ω m l) le_rfl b,e z t]

end FlightCut

end
end MandelbrotArea.Periods.Surgery
