module

public import MandelbrotArea.DiskIndexBranch
public import MandelbrotArea.GraphThrough
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Choose

/-!
# Analytic level sets and positivity on nonconstant slices
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

@[expose] public def Fiber (F : ℂ → ℂ → ℂ) (w : ℂ) : Set (ℂ × ℂ) :=
  {p | F p.1 p.2 = w}

public lemma CutAt.vertical (l : CutAt (Fiber F w) a x) :
    (∀ᶠ y in 𝓝 x, F a y = w) ∨ ∀ᶠ y in 𝓝 x, F a y = w → y = x := by
  obtain ⟨r,p,h⟩ := l
  by_cases d : ∀ y ∈ ball x r, F a y = w
  · exact Or.inl (Eventually.mono (ball_mem_nhds x p) d)
  right
  push Not at d
  obtain ⟨t,u,v⟩ := d
  have b := mem_ball_self (x:=a) p
  obtain ⟨P,g,j,k⟩ := h (a,t) ⟨b,u⟩ v
  let f := fun y ↦ P (a,y)
  have e : AnalyticOnNhd ℂ f (ball x r) := fun z m ↦
    (g _ ⟨b,m⟩).comp (analyticAt_const.prod analyticAt_id)
  have m : x ∈ ball x r := mem_ball_self p
  rcases (e _ m).eventually_eq_zero_or_eventually_ne_zero with t|t
  · exact (k (e.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected m t u)).elim
  filter_upwards [eventually_nhdsWithin_iff.mp t,ball_mem_nhds x p] with z n l
  exact fun s ↦ by_contradiction (fun q ↦ n q (j _ ⟨⟨b,l⟩,s⟩))

/-- On a nonconstant connected slice an analytic fiber is discrete.
Only analyticity of the equations is used. -/
public theorem isolated_vertical (o : IsOpen V) (d : IsPreconnected V)
    (c : ContinuousOn (F a) V) (h : ∀ y ∈ V, F a y = w → CutAt (Fiber F w) a y)
    (b : ∃ z ∈ V, F a z ≠ w) (m : x ∈ V) :
    ∀ᶠ y in 𝓝 x, F a y = w → y = x := by
  let L := fun z ↦ ∀ᶠ y in 𝓝 z, F a y = w
  have j (z) (e : z ∈ V) : L z ∨ ∀ᶠ y in 𝓝 z, F a y = w → y = z := by
    by_cases i : F a z = w
    · exact (h _ e i).vertical
    exact .inr (((c.continuousAt (o.mem_nhds e)).eventually_ne i).mono
      (fun _ n f ↦ (n f).elim))
  obtain ⟨z,k,n⟩ := b
  have l : L x ↔ L z := by
    refine d.induction₂ (fun y v ↦ L y ↔ L v) ?_
      (fun _ _ _ _ _ _ i j ↦ i.trans j) (fun _ _ _ _ i ↦ i.symm) m k
    intro y e
    by_cases f : L y
    · exact (eventually_eventually_nhds.mpr f).filter_mono nhdsWithin_le_nhds |>.mono
        (fun _ r ↦ iff_of_true f r)
    filter_upwards [((j y e).resolve_left f).filter_mono nhdsWithin_le_nhds] with v r
    exact iff_of_false f (fun t ↦ f ((r (show ∀ᶠ u in 𝓝 v, F a u = w from t).self_of_nhds)
      ▸ (show L v from t)))
  exact (j _ m).resolve_left (fun u ↦ n (show ∀ᶠ v in 𝓝 z, F a v = w from l.mp u).self_of_nhds)

/-- Family inputs used to construct local holomorphic motions. The open
parameter domain U and disk of transverse perturbations V are independent
of the target subset E. No condition on inverse branches is imposed. -/
public structure Surface (F : ℂ → ℂ → ℂ) (U V E : Set ℂ) : Prop where
  base : IsOpen U
  domain : IsOpen V
  connected : IsPreconnected V
  cont : ContinuousOn (uncurry F) (U ×ˢ V)
  cut : ∀ a ∈ U, ∀ x ∈ V, F a x ∈ E → CutAt (Fiber F (F a x)) a x
  analytic : ∀ a ∈ U, ∀ x ∈ V, F a x ∈ interior E → AnalyticAt ℂ (F a) x
  boundary : ∀ a ∈ U, ∀ x ∈ V, F a x ∈ E →
    AnalyticAt ℂ (F a) x ∨ x ∈ closure (F a ⁻¹' interior E)

public lemma Surface.slice (l : Surface F U V E) (m : a ∈ U) : ContinuousOn (F a) V :=
  l.cont.comp (f:=fun x ↦ (a,x)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ t ↦ ⟨m,t⟩)

public lemma Surface.at_pair (l : Surface F U V E) (m : a ∈ U) (b : x ∈ V) :
    ContinuousAt (uncurry F) (a,x) :=
  l.cont.continuousAt ((l.base.prod l.domain).mem_nhds ⟨m,b⟩)

public lemma Surface.positive (l : Surface F U V E) (m : a ∈ U)
    (d : ∃ y ∈ V, ∃ z ∈ V, F a y ≠ F a z) (b : x ∈ V) (i : F a x ∈ E) :
    Positive (fun y ↦ F a y - F a x) x := by
  refine positive_of_centers (l.domain.mem_nhds b) (l.slice m) i interior_subset ?_
    (l.analytic _ m) (l.boundary _ m _ b i)
  intro z t e
  refine isolated_vertical l.domain l.connected (l.slice m) ?_ ?_ t
  · intro u v w
    rw [← w]
    exact l.cut _ m _ v (w.symm ▸ e)
  obtain ⟨y,g,k,h,n⟩ := d
  by_cases q : F a y = F a z
  · exact ⟨k,h,fun p ↦ n (q.trans p.symm)⟩
  exact ⟨y,g,q⟩

end
end MandelbrotArea.Periods.Parapuzzle
