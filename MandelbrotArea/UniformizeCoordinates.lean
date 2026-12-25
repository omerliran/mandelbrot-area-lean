module

public import MandelbrotArea.UniformizeChange
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible

/-!
# Exact disk coordinates for a deformation by a plane homeomorphism
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

variable {H : ℂ ≃ₜ ℂ} {φ ψ : ℂ → ℂ}

public lemma moving_source (d : DiskMap φ U) (o : IsOpen U)
    (k : IsCompact (closure U)) (u : (0:ℂ) ∈ U) (e : H 0 = 0) :
    ∃ α : ℂ → ℂ, DiskMap α (H '' U) ∧ α 0 = 0 := by
  have h : IsSimplyConnected (H '' U) := by
    rw [H.isSimplyConnected_image]
    obtain ⟨b⟩ := d.homeo
    let _ : ContractibleSpace (↥Renorm.disk) :=
      (convex_ball (0:ℂ) 1).contractibleSpace ⟨_,Charts.center_mem⟩
    exact b.symm.toHomotopyEquiv.simplyConnectedSpace
  exact riemann (H.isOpenMap _ o) h
    ((k.image H.continuous).isBounded.subset (image_mono subset_closure)) ⟨0,u,e⟩

public theorem coordinates (q : QuadraticLike f U V) (e : H 0 = 0)
    (d : AnalyticOnNhd ℂ g (H '' U)) (t : ∀ z ∈ U, g (H z) = H (f z)) :
    ∃ α β : ℂ → ℂ, DiskMap α (H '' U) ∧ DiskMap β (H '' V) ∧ α 0 = 0 ∧
      ∀ z ∈ Renorm.disk, g (α z) = β (z^2) := by
  obtain ⟨φ,ψ,p,b,r,c⟩ := q.degree_two
  obtain ⟨α,a,i⟩ := moving_source p q.open_source q.relatively_compact q.critical_mem e
  let A := H ∘ φ
  let B := invFunOn φ Renorm.disk ∘ H.symm
  have m : BijOn A Renorm.disk (H '' U) := (H.injective.injOn.bijOn_image).comp p.bij
  have l : ContinuousOn A Renorm.disk := H.continuous.comp_continuousOn p.analytic.continuousOn
  have v : MapsTo H.symm (H '' U) U := by
    rintro _ ⟨x,h,rfl⟩
    simpa using h
  have k : ContinuousOn B (H '' U) := p.inverse.continuousOn.comp H.symm.continuous.continuousOn v
  have y : InvOn B A Renorm.disk (H '' U) := by
    constructor
    · intro x h
      simp only [B,A,comp_apply,H.symm_apply_apply,p.bij.invOn_invFunOn.1 h]
    rintro _ ⟨x,h,rfl⟩
    simp only [B,A,comp_apply,H.symm_apply_apply,p.bij.invOn_invFunOn.2 h]
  let L := B ∘ α
  let R := invFunOn α Renorm.disk ∘ A
  have j := (y.symm.bijOn (p.bij.surjOn.mapsTo_invFunOn.comp v) m.mapsTo).comp a.bij
  have u : MapsTo R Renorm.disk Renorm.disk := a.bij.surjOn.mapsTo_invFunOn.comp m.mapsTo
  have w : ∀ x ∈ Renorm.disk, L (R x) = x := by
    intro x h
    simp only [L,R,comp_apply,a.bij.invOn_invFunOn.2 (m.mapsTo h)]
    exact y.1 h
  have h₀ : L 0 = 0 := by
    have x := y.1 Charts.center_mem
    change B (H (φ 0)) = 0 at x
    rw [r,e] at x
    exact (congrArg B i).trans x
  have x : AnalyticOnNhd ℂ (g ∘ α) Renorm.disk :=
    fun z h ↦ (d _ (a.bij.mapsTo h)).comp (a.analytic _ h)
  have j' : BijOn (H ∘ ψ) Renorm.disk (H '' V) := H.injective.injOn.bijOn_image.comp b.bij
  obtain ⟨β,m',c'⟩ := change x j u (k.comp a.analytic.continuousOn a.bij.mapsTo)
    (a.inverse.continuousOn.comp l m.mapsTo) w h₀ j' (by
      intro z h
      have b₀ : A (L z) = α z := y.2 (a.bij.mapsTo h)
      change g (α z) = H (ψ (L z ^ 2))
      rw [← b₀,show A (L z) = H (φ (L z)) from rfl,t _ (p.bij.mapsTo (j.mapsTo h)),
        c _ (j.mapsTo h)])
  exact ⟨α,β,a,m',i,c'⟩

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle
