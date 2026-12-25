module

public import MandelbrotArea.CollarGermMark
public import MandelbrotArea.DiskLift
public import MandelbrotArea.MovingRadius
public import MandelbrotArea.SquaringChart
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inner quadratic-like restriction in exact disk coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Collar
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {J L : ι → Set ℂ}

/-- Pull a target disk containing the source back under the original
cover. The square-root lift gives the source chart. -/
public theorem retarget (d : QuadraticLike f U V) {τ : ℂ → ℂ}
    (chart : DiskMap τ T) (o : IsOpen T) (c : IsCompact (closure T))
    (w : U ⊆ T) (v : closure T ⊆ V) (l : f 0 ∈ T) :
    QuadraticLike f (U ∩ f ⁻¹' T) T := by
  have m := d.proper _ v c
  have k : closure (U ∩ f ⁻¹' T) ⊆ U ∩ f ⁻¹' closure T :=
    closure_minimal (inter_subset_inter_right _ (preimage_mono subset_closure)) m.isClosed
  have u : T ⊆ V := subset_closure.trans v
  refine ⟨d.analytic.continuousOn.isOpen_inter_preimage d.open_source o,
    o,m.of_isClosed_subset isClosed_closure k,k.trans (inter_subset_left.trans w),
    d.analytic.mono inter_subset_left,fun _ i ↦ i.2,?_,?_⟩
  · intro K p c
    rw [inter_assoc,← preimage_inter,inter_eq_self_of_subset_right p]
    exact d.proper K (p.trans u) c
  obtain ⟨φ,ψ,p,q,z,r⟩ := d.degree_two
  obtain ⟨v,i,t⟩ := chart.bij.surjOn l
  obtain ⟨α,a,b,_⟩ := ReturnJet.rebase chart i
  obtain ⟨g,j,h,y⟩ := ReturnJet.factor_chart q a.analytic (a.bij.mapsTo.mono_right u)
  have e : g 0 = 0 := by
    apply q.bij.injOn (h Charts.center_mem) Charts.center_mem
    have w := r 0 Charts.center_mem
    rw [z,zero_pow (by decide : 2 ≠ 0)] at w
    rw [y 0 Charts.center_mem,b,t,w]
  have inj : InjOn g Renorm.disk := by
    intro x hx y' hy w
    exact a.bij.injOn hx hy (by rw [← y _ hx,← y _ hy,w])
  obtain ⟨β,p',b',m'⟩ := square_chart j inj e
  let D := squarePre (g '' Renorm.disk)
  have k' : D ⊆ Renorm.disk := by
    rintro x ⟨y',i',s'⟩
    change g y' = x^2 at s'
    exact disk_unsquare (s' ▸ h i')
  have bij : BijOn φ D (U ∩ f ⁻¹' T) := by
    refine ⟨?_,p.bij.injOn.mono k',?_⟩
    · intro x hx
      refine ⟨p.bij.mapsTo (k' hx),?_⟩
      obtain ⟨y',i',s'⟩ := hx
      change g y' = x^2 at s'
      rw [mem_preimage,r _ (k' ⟨_,i',s'⟩),← s',y _ i']
      exact a.bij.mapsTo i'
    rintro x ⟨i',l'⟩
    obtain ⟨w,t',rfl⟩ := p.bij.surjOn i'
    obtain ⟨b₀,i₀,e₀⟩ := a.bij.surjOn l'
    refine ⟨w,⟨b₀,i₀,?_⟩,rfl⟩
    exact q.bij.injOn (h i₀) (disk_square t') (by rw [y _ i₀,e₀,r _ t'])
  refine ⟨φ ∘ β,α,DiskMap.of_bij ?_ (bij.comp p'.bij),a,by simp [b',z],?_⟩
  · exact fun x hx ↦ (p.analytic _ (k' (p'.bij.mapsTo hx))).comp (p'.analytic _ hx)
  intro x hx
  rw [comp_apply,r _ (k' (p'.bij.mapsTo hx)),m' _ hx,y _ (disk_square hx)]


/-- Pull back the source itself. The new disk coordinate comes from
factoring the inclusion through the old target and lifting the square. -/
public theorem pull (d : QuadraticLike f U V) (l : f 0 ∈ U) :
    QuadraticLike f (U ∩ f ⁻¹' U) U := by
  obtain ⟨_,_,p,_⟩ := d.degree_two
  exact retarget d p d.open_source d.relatively_compact Subset.rfl d.inside l

end Collar
end
end MandelbrotArea.Periods.Parapuzzle
