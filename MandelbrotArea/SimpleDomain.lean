module

public import MandelbrotArea.SimpleDomainRoot
public import MandelbrotArea.UniformizeOptimal
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Field
import Ray.Schwarz.Mobius

/-!
# Riemann coordinates under an entire-function hull condition

For a nonvanishing function we first choose normalized square roots on
compact connected subsets through a common point. The hull condition
makes these choices possible. Uniqueness on each subset glues them to a
root on the open domain. The extremal disk map is then surjective.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

open MandelbrotArea.Periods.Parapuzzle.Extremal Recurrence

variable {U F : Set ℂ} {a b w : ℂ} {f g h : ℂ → ℂ}

private lemma compact_through (o : IsOpen U) (s : IsPreconnected U)
    (i : a ∈ U) (x : ℂ) (j : x ∈ U) :
    ∃ K ⊆ U, IsCompact K ∧ IsPreconnected K ∧ a ∈ K ∧ K ∈ 𝓝 x := by
  obtain ⟨r,p,v⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds j)
  have d := (o.isConnected_iff_isPathConnected.mp ⟨⟨a,i⟩,s⟩).joinedIn a i x j
  have k : range d.somePath ⊆ U := range_subset_iff.mpr d.somePath_mem
  refine ⟨range d.somePath ∪ closedBall x r,union_subset k v,
    (isCompact_range d.somePath.continuous).union (isCompact_closedBall _ _),
    (isPreconnected_range d.somePath.continuous).union x d.somePath.target_mem_range
      (mem_closedBall_self p.le) isPreconnected_closedBall,
    Or.inl d.somePath.source_mem_range,?_⟩
  exact mem_of_superset (closedBall_mem_nhds _ p) subset_union_right

private structure NormalRoot (f : ℂ → ℂ) (F : Set ℂ) (a : ℂ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g F
  sq : ∀ z ∈ F, g z ^ 2 = f z
  mark : g a = Complex.sqrt (f a)

private lemma root_on_compact
    (full : ∀ K ⊆ U, IsCompact K → IsConnected K → Envelope.solid K ⊆ U)
    (c : ContinuousOn f U) (n : ∀ z ∈ U, f z ≠ 0) (u : F ⊆ U)
    (k : IsCompact F) (s : IsPreconnected F) (i : a ∈ F) :
    ∃ g, NormalRoot f F a g := by
  have v := full F u k ⟨⟨a,i⟩,s⟩
  have e : Envelope.solid (Envelope.solid F) ⊆ Envelope.solid F :=
    fun _ y G t R p l ↦ y G t R p (fun _ x ↦ x G t R p l)
  obtain ⟨g,d,q⟩ := solid_root (Envelope.compact k) e (c.mono v) (fun _ j ↦ n _ (v j))
  have b := Envelope.subset F
  have w : g a ^ 2 = Complex.sqrt (f a) ^ 2 := by
    rw [Complex.sqrt,Complex.cpow_ofNat_inv_pow,q a (b i)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp w with l|l
  · exact ⟨g,d.mono b,fun _ j ↦ q _ (b j),l⟩
  refine ⟨fun z ↦ -g z,(d.mono b).neg,fun z j ↦ ?_,by rw [l,neg_neg]⟩
  rw [neg_sq,q _ (b j)]

private lemma NormalRoot.same (d : NormalRoot f F a g) (e : NormalRoot f U a h)
    (u : F ⊆ U) (s : IsPreconnected F) (i : a ∈ F) (n : ∀ z ∈ F, f z ≠ 0) :
    EqOn g h F := by
  refine s.eq_of_sq_eq d.cont (e.cont.mono u) ?_ ?_ i (d.mark.trans e.mark.symm)
  · intro x j
    exact (d.sq x j).trans (e.sq x (u j)).symm
  intro x j k
  apply n x j
  rw [← e.sq x (u j),k,zero_pow (by decide : 2 ≠ 0)]

/-- A square root on an open connected domain containing the hulls of
its compact connected subsets, normalized at a prescribed point. -/
public theorem hull_root (o : IsOpen U) (s : IsPreconnected U) (i : a ∈ U)
    (full : ∀ K ⊆ U, IsCompact K → IsConnected K → Envelope.solid K ⊆ U)
    (c : AnalyticOnNhd ℂ f U) (n : 0 ∉ f '' U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g a = Complex.sqrt (f a) ∧
      ∀ z, g z ^ 2 = f z := by
  have v (x : ℂ) (j : x ∈ U) : f x ≠ 0 := fun t ↦ n ⟨x,j,t⟩
  choose K sub k pre m nb using compact_through o s i
  choose g G using fun x j ↦ root_on_compact full c.continuousOn v
    (sub x j) (k x j) (pre x j) (m x j)
  let R (x : ℂ) := if j : x ∈ U then g x j x else Complex.sqrt (f x)
  have eq (x : ℂ) (j : x ∈ U) : R x = g x j x := dite_eq_left j
  have sq (x : ℂ) : R x ^ 2 = f x := by
    by_cases j : x ∈ U
    · rw [eq x j]
      exact (G x j).sq _ (mem_of_mem_nhds (nb x j))
    simp only [R,dite_eq_right j,Complex.sqrt,Complex.cpow_ofNat_inv_pow]
  refine ⟨R,?_,(eq a i).trans (G a i).mark,sq⟩
  intro x j
  have same : R =ᶠ[𝓝 x] g x j := by
    filter_upwards [nb x j] with z l
    have t := sub x j l
    have u := union_subset (sub x j) (sub z t)
    have b := (pre x j).union a (m x j) (m z t) (pre z t)
    obtain ⟨h,H⟩ := root_on_compact full c.continuousOn v u ((k x j).union (k z t))
      b (Or.inl (m x j))
    have e := (G x j).same H subset_union_left (pre x j) (m x j)
      (fun _ p ↦ v _ (sub x j p)) l
    have d := (G z t).same H subset_union_right (pre z t) (m z t)
      (fun _ p ↦ v _ (sub z t p)) (mem_of_mem_nhds (nb z t))
    exact (eq z t).trans (d.trans e.symm)
  apply unsquare (((G x j).cont.continuousAt (nb x j)).congr same.symm)
  · rw [show (fun z ↦ R z ^ 2) = f from funext sq]
    exact c _ j
  intro e
  apply v x j
  rw [← sq x,e,zero_pow (by decide : 2 ≠ 0)]

private lemma improve (d : Fixed f U a) (o : IsOpen U) (s : IsPreconnected U)
    (full : ∀ K ⊆ U, IsCompact K → IsConnected K → Envelope.solid K ⊆ U)
    (i : a ∈ U) (l : b ∈ U) (ne : a ≠ b)
    (p : w ∈ disk) (v : w ∉ f '' U) :
    ∃ g : ℂ → ℂ, Fixed g U a ∧ ‖f b‖ < ‖g b‖ := by
  obtain ⟨an,m,q⟩ := turn p d.into d.analytic d.inj
  have u : 0 ∉ (mobius w ∘ f) '' U := by
    rintro ⟨z,k,e⟩
    exact v ⟨z,k,((mobius_eq_zero_iff (mem_ball_zero_iff.mp p)
      (mem_ball_zero_iff.mp (d.into k))).mp e).symm⟩
  obtain ⟨r,h,_,t⟩ := hull_root o s i full an u
  have k : MapsTo r U disk := fun z j ↦ disk_unsquare (by rw [t]; exact m j)
  have r₀ : InjOn r U := fun _ e _ y a ↦ q e y (by rw [← t,← t,a])
  obtain ⟨d₁,m₁,q₁⟩ := turn (k i) k h r₀
  refine ⟨_,⟨d₁,m₁,q₁,mobius_self⟩,?_⟩
  have x : 0 < ‖mobius (r a) (r b)‖ := by
    rw [norm_pos_iff]
    exact fun e ↦ ne (q₁ i l (by simp only [comp_apply,mobius_self,e]))
  have y := norm_mobius_lt_one
    (show ‖-r a‖ < 1 by rw [norm_neg]; exact mem_ball_zero_iff.mp (k i))
    (mem_ball_zero_iff.mp (k l))
  have z := mobius_pair (r a) (r b)
  rw [t,t,comp_apply,comp_apply,d.center,mobius_zero,mobius_mobius
    (mem_ball_zero_iff.mp p) (mem_ball_zero_iff.mp (d.into l))] at z
  rw [z,comp_apply]
  exact mul_lt_of_lt_one_right x y

/-- Riemann mapping with prescribed center for a bounded open connected
domain which contains the entire hull of each of its compact continua. -/
public theorem riemann (o : IsOpen U) (s : IsPreconnected U)
    (h : Bornology.IsBounded U) (i : a ∈ U)
    (full : ∀ K ⊆ U, IsCompact K → IsConnected K → Envelope.solid K ⊆ U) :
    ∃ φ : ℂ → ℂ, DiskMap φ U ∧ φ 0 = a := by
  obtain ⟨b,j,k⟩ := ((o.eventually_mem i).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:={a}ᶜ) (a:=a))).exists
  obtain ⟨f,d,m⟩ := optimal o s h i j (show a ≠ b from fun e ↦ k e.symm)
  have p : BijOn f U disk := by
    refine ⟨d.into,d.inj,?_⟩
    intro w u
    by_contra v
    obtain ⟨g,l,t⟩ := improve d o s full i j (fun e ↦ k e.symm) u v
    exact (not_lt.mpr (m g l)) t
  refine ⟨invFunOn f U,DiskMap.of_bij ?_ (p.invOn_invFunOn.symm.bijOn
    p.surjOn.mapsTo_invFunOn p.mapsTo),?_⟩
  · intro z y
    obtain ⟨x,l,rfl⟩ := p.surjOn y
    exact inverse_analytic o d.inj l (d.analytic x l)
  rw [← d.center]
  exact d.inj.leftInvOn_invFunOn i

end
end MandelbrotArea.Periods.Renorm.Coverage
