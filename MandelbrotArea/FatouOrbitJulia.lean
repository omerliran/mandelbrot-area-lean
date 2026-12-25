module

public import MandelbrotArea.FatouOrbitResidue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.AbsMax

/-!
# Empty bounded-orbit interior when all cycles repel
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

private def moment (f : ℂ → ℂ) : ℂ := ∫ t in ball (0:ℂ) 4, f t

private lemma cross (a : c ∈ M) (d : Invariant c f 1) (e : Invariant c g 1)
    (p : x ∈ frontier (body c)) :
    moment g * velocity f x = moment f * velocity g x := by
  let h := fun z ↦ moment g * f z - moment f * g z
  have v : Invariant c h (‖moment g‖ + ‖moment f‖) := by
    refine ⟨by positivity,(measurable_const.mul d.measurable).sub
      (measurable_const.mul e.measurable),?_,?_,?_⟩
    · intro z
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (d.bound z))
        (mul_le_of_le_one_right (norm_nonneg _) (e.bound z))
    · intro z b
      simp [h,d.outside z b,e.outside z b]
    intro z
    rw [show h (quad c z) = moment g * f (quad c z)-moment f*g (quad c z) from rfl,
      d.step,e.step]
    unfold h
    ring
  have m : moment h = 0 := by
    unfold moment h
    rw [integral_sub (d.integrable.const_mul (moment g)) (e.integrable.const_mul (moment f)),
      integral_const_mul,integral_const_mul]
    exact sub_eq_zero.mpr (mul_comm (moment g) (moment f))
  apply sub_eq_zero.mp
  rw [← velocity_boundary a v m p,velocity,velocity,velocity,
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub ((velocity_integrable d.measurable d.bound x).const_mul _)
      ((velocity_integrable e.measurable e.bound x).const_mul _)]
  simp only [h,sub_mul,mul_assoc]

/-- If every cycle repels then the entire filled Julia set is its
boundary. The proof uses neither a general wandering-domain theorem
nor the classification of periodic Fatou components. -/
public theorem empty_interior (a : c ∈ M) (u : Repelling c) :
    interior (body c) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x p
  let U := connectedComponentIn (interior (body c)) x
  have b : IsPreconnected U := isPreconnected_connectedComponentIn
  have o : IsOpen U := isOpen_interior.connectedComponentIn
  have s : U ⊆ interior (body c) := connectedComponentIn_subset _ _
  have h : x ∈ U := mem_connectedComponentIn p
  have k := (body_compact a).isBounded.subset (s.trans interior_subset)
  have r : frontier U ⊆ frontier (body c) := by
    intro z l
    exact ⟨closure_mono (s.trans interior_subset) l.1,
      fun e ↦ l.2 (o.subset_interior_iff.mpr Subset.rfl (component_closed p l.1 e))⟩
  have w : U ∩ {x}ᶜ ∈ 𝓝[≠] x := inter_mem
    (mem_nhdsWithin_of_mem_nhds (o.mem_nhds h)) self_mem_nhdsWithin
  obtain ⟨y,m,e⟩ := Filter.nonempty_of_mem w
  have ne : x-y ≠ 0 := sub_ne_zero.mpr (Ne.symm (show y ≠ x from e))
  obtain ⟨f,H,d,t,n,l⟩ := residue a u o b s h
  obtain ⟨g,G,d',t',n',l'⟩ := residue a u o b s m
  have v : moment g ≠ 0 := by
    intro v
    apply n'
    have g₀ : EqOn G (fun _ ↦ (0:ℂ)) (frontier U) := by
      intro z hz
      rw [l' z hz,velocity_boundary a d' v (r hz),mul_zero]
    exact Complex.eqOn_of_eqOn_frontier k t' diffContOnCl_const g₀ m
  let L := fun z ↦ moment g * ((z-y)*H z)
  let R := fun z ↦ moment f * ((z-x)*G z)
  have D : DiffContOnCl ℂ L U :=
    ⟨((differentiableOn_id.sub_const y).mul t.differentiableOn).const_mul _,
      ((continuousOn_id.sub continuousOn_const).mul t.continuousOn).const_mul _⟩
  have E : DiffContOnCl ℂ R U :=
    ⟨((differentiableOn_id.sub_const x).mul t'.differentiableOn).const_mul _,
      ((continuousOn_id.sub continuousOn_const).mul t'.continuousOn).const_mul _⟩
  have W : EqOn L R (frontier U) := by
    intro z hz
    unfold L R
    rw [l z hz,l' z hz]
    linear_combination (z-x)*(z-y)*(cross a d d' (r hz))
  have Y : L x = R x := Complex.eqOn_of_eqOn_frontier k D E W h
  exact mul_ne_zero v (mul_ne_zero ne n) (Y.trans (by simp [R]))

public theorem filled_eq_frontier (a : c ∈ M) (u : Repelling c) :
    body c = frontier (body c) := by
  rw [frontier,(body_compact a).isClosed.closure_eq,empty_interior a u,sdiff_empty]

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
