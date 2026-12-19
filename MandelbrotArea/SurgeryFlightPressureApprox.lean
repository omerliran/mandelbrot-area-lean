module

public import MandelbrotArea.SurgeryFlightPressureDry
public import MandelbrotArea.QuadTaylorScale
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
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
# Approximating a polynomial off all scaled postcritical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
variable {R₀ : ι → ℝ} {J : ℕ}
variable {B₀ : ι → Fin (N+1) → ℂ}

public lemma extract (L : Ultrafilter ι) (u : ∀ i j, ‖B₀ i j‖ ≤ 1)
    (v : ∀ i, 1 ≤ ∑ j, ‖B₀ i j‖) :
    ∃ b₀ : Fin (N+1) → ℂ, b₀ ≠ 0 ∧
      ∀ j, Tendsto (fun i ↦ B₀ i j) (L:Filter ι) (𝓝 (b₀ j)) := by
  choose b₀ w using fun j ↦ Univalent.cluster L (fun i ↦ B₀ i j) (fun i ↦ u i j)
  refine ⟨b₀,?_,w⟩
  intro f
  have t : 1 ≤ ∑ j, ‖b₀ j‖ :=
    ge_of_tendsto (tendsto_finsetSum Finset.univ (fun j _ ↦ (w j).norm))
      (Eventually.of_forall v)
  simp [f] at t
  exact zero_lt_one.not_ge t

public lemma approximate (p : 0 < ‖z‖) (u : z ∈ clear l c κ₀)
    (r : Tendsto R₀ l atTop) (a : ∀ j, Tendsto (fun i ↦ B₀ i j) l (𝓝 (b₀ j)))
    (q : ∀ i x, TestedOn c (κ₀ i) (R₀ i) x →
      ‖forms c κ₀ Z₀ i x - poly (B₀ i) x‖ ≤ 1/R₀ i) :
    Regular l (forms c κ₀ Z₀) (poly b₀) z := by
  let l₁ := l ×ˢ 𝓝 z
  have L : Tendsto (fun j : ι × ℂ ↦ poly (B₀ j.1) j.2) l₁ (𝓝 (poly b₀ z)) :=
    tendsto_finsetSum Finset.univ (fun j _ ↦
      ((a j).comp tendsto_fst).mul (tendsto_snd.pow (j:ℕ)))
  have X := tendsto_const_nhds.div_atTop (a:=(1:ℝ)) (r.comp
    (tendsto_fst : Tendsto Prod.fst l₁ l))
  rw [Regular,Metric.tendsto_nhds]
  intro ε d
  filter_upwards [eventual_test p u r tendsto_fst tendsto_snd,
    X.eventually_lt_const (half_pos d),Metric.tendsto_nhds.mp L _ (half_pos d)]
    with j e g h
  have A := q _ _ e
  rw [←dist_eq_norm] at A
  change 1/R₀ j.1 < ε/2 at g
  linarith only [A,g,h,dist_triangle (forms c κ₀ Z₀ j.1 j.2) (poly (B₀ j.1) j.2) (poly b₀ z)]

public lemma clear_domain (s : InfiniteReturns c) (b : 1 ≤ B) (L : Ultrafilter ι)
    (h : ∀ i, Shielded c (κ₀ i) B) :
    ∃ U : Set ℂ, ∃ t : ℝ, 0 < t ∧ IsOpen U ∧ Dense U ∧
      ∀ x : ℂ, (0 < ‖x‖ ∧ ‖x‖ < t) ∨ x ∈ U →
        0 < ‖x‖ ∧ x ∈ clear (L:Filter ι) c κ₀ := by
  let W := clear (L:Filter ι) c κ₀
  have o : IsOpen W := clear_open _ _ _
  have i := clear_dense L s b h
  obtain ⟨t,q,T⟩ := Metric.isOpen_iff.mp o _ (clear_origin s b h)
  refine ⟨W \ {0},t,q,o.sdiff isClosed_singleton,?_,?_⟩
  · rw [dense_iff_inter_open]
    rintro D a j
    obtain ⟨y,g⟩ := i.inter_open_nonempty D a j
    by_contra! f
    have e : D ∩ W ⊆ {0} := by
      intro x m
      by_contra k
      exact Set.notMem_empty x (f ▸ (show x ∈ D ∩ (W \ {0}) from ⟨m.1,m.2,k⟩))
    exact (infinite_of_mem_nhds _ ((a.inter o).mem_nhds g)) ((finite_singleton _).subset e)
  rintro x (m|m)
  · exact ⟨m.1,T (mem_ball_zero_iff.mpr m.2)⟩
  exact ⟨norm_pos_iff.mpr m.2,m.1⟩

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
