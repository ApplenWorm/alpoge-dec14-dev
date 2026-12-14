module

public import P.M07926

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w703576
open Finsupp Submodule

section Ring
variable {R : Type} [CommRing R] {g g' : w666990 R} {d : ℕ}

abbrev v657442 (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) := supported R R (s : Set ℕ)

theorem w094216 {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ v657442 R s ↔ a.support ⊆ s := by
  rw [mem_supported, Finset.coe_subset]
theorem w164886 {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ v657442 R s :=
  single_mem_supported R 1 h
theorem w513227 (s : Finset ℕ) : v657442 R s = span R ((fun l => single l (1 : R)) '' s) := supported_eq_span_single R _

theorem w305617 (hg : w666990.w231743 g d) {a : ℕ →₀ R} (ha : a ∈ v657442 R (Finset.range d)) : g.1 a ∈ v657442 R (Finset.range d) := by
  have : (v657442 R (Finset.range d)).map g.1.toLinearMap ≤ v657442 R (Finset.range d) := by
    conv_lhs => rw [w513227, map_span]
    rw [span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact w094216.2 (hg.2 l (by simpa using hl))
  exact this ⟨a, ha, rfl⟩

theorem w178843 (hg : w666990.w231743 g d) {a : ℕ →₀ R} (ha : a ∈ supported R R {l | ¬l < d}) : g.1 a = a := by
  rw [supported_eq_span_single] at ha
  refine LinearMap.eqOn_span (f := g.1.toLinearMap) (g := LinearMap.id) ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact hg.1 l (not_lt.1 hl)

theorem w528022 (d : ℕ) (a : ℕ →₀ R) : ∃ b ∈ v657442 R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d},
    a = b + c :=
  ⟨a.filter (· < d), w094216.2 fun l hl => by simp_all, a.filter (¬ · < d), fun l hl => by simp_all,
    (filter_add_filter_not a _).symm⟩

theorem w461876 {c : ℕ →₀ R} (h : c ∈ v657442 R (Finset.range d)) (h' : c ∈ supported R R {l | ¬l < d}) :
    c = 0 := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun l hl => h' hl (by simpa using h hl))

theorem w008213 (d : ℕ) : w666990.w231743 (1 : w666990 R) d :=
  ⟨fun _ _ => rfl, fun _ hl => w094216.1 (w164886 (Finset.mem_range.2 hl))⟩
theorem w185742 (hg : w666990.w231743 g d) {d' : ℕ} (h : d ≤ d') : w666990.w231743 g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hd | hd
  · exact (hg.2 l hd).trans (Finset.range_mono h)
  · rw [hg.1 l hd]
    exact w094216.1 (w164886 (Finset.mem_range.2 hl))
theorem w051850 (hg : w666990.w231743 g d) (hg' : w666990.w231743 g' d) : w666990.w231743 (g * g') d :=
  ⟨fun l hl => by rw [Subgroup.coe_mul, LinearEquiv.mul_apply, hg'.1 l hl, hg.1 l hl],
    fun l hl => w094216.1 (w305617 hg (w094216.2 (hg'.2 l hl)))⟩
theorem w337071 (hg : w666990.w231743 g d) {a : ℕ →₀ R} (ha : g.1 a ∈ v657442 R (Finset.range d)) :
    a ∈ v657442 R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := w528022 d a
  rw [map_add, w178843 hg hc, Submodule.add_mem_iff_right _ (w305617 hg hb)] at ha
  exact add_mem hb ha
theorem w435398 (hg : w666990.w231743 g d) : w666990.w231743 g⁻¹ d := by
  refine ⟨fun l hl => ?_, fun l hl => w094216.1 (w337071 hg ?_)⟩
  · conv_lhs => rw [← hg.1 l hl]
    exact g.1.symm_apply_apply _
  · exact (g.1.apply_symm_apply _).symm ▸ w164886 (Finset.mem_range.2 hl)
theorem w527341 (hg : w666990.w231743 g d) : (v657442 R (Finset.range d)).map g.1.toLinearMap = v657442 R (Finset.range d) :=
  le_antisymm (map_le_iff_le_comap.2 fun _ => w305617 hg) fun a ha =>
    ⟨g⁻¹.1 a, w305617 (w435398 hg) ha, g.1.apply_symm_apply a⟩

def w269636 (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : w666990 R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem w539349 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ) (x : ℕ →₀ R) :
    (w269636 ψ w h hψ).1 x = x + ψ x • w := LinearEquiv.dilatransvection.apply
theorem w250638 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ) (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0)
    (h₂ : w ∈ v657442 R (Finset.range d)) : w666990.w231743 (w269636 ψ w h hψ) d :=
  ⟨fun l hl => by rw [w539349, h₁ l hl, zero_smul, add_zero], fun l hl => by
    rw [w539349]
    exact w094216.1 (add_mem (w164886 (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))⟩

theorem w431203 {a : ℕ →₀ R} (ha : a ∈ v657442 R (Finset.range d)) : a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun β => a β • single β (1 : R)) d]
  conv_lhs => rw [← a.sum_single, a.sum_of_support_subset (w094216.1 ha) _ fun i _ => single_zero i]
  simp

theorem w908931 (hg : w666990.w231743 g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  refine IsUnit.of_mul_eq_one (Matrix.of fun β α : Fin d => g⁻¹.1 (single β 1) (π α)) ?_
  ext α α'
  have e := congrArg (fun x => g⁻¹.1 x (π α')) (w431203 (w305617 hg (w164886 (Finset.mem_range.2 (π α).2))))
  simp only [map_sum, map_smul, coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at e
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← e, show g⁻¹.1 (g.1 (single (π α : ℕ) 1)) = single (π α : ℕ) 1 from g.1.symm_apply_apply _, single_apply,
    Matrix.one_apply]
  simp [Fin.ext_iff.symm]
end Ring

section Field
variable {F : Type} [Field F] {d : ℕ}

theorem w474599 (s : Finset ℕ) : Module.finrank F (v657442 F s) = s.card := by
  rw [(supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  simp

theorem w345160 {b : ℕ → ℕ →₀ F} (hb : LinearIndepOn F b (Finset.range d : Set ℕ))
    (hs : span F (b '' (Finset.range d : Set ℕ)) = v657442 F (Finset.range d)) :
    ∃ g : w666990 F, w666990.w231743 g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  let φ := linearCombination F fun l => if l < d then b l else single l 1
  have low : ∀ a ∈ v657442 F (Finset.range d), φ a = linearCombination F b a := fun a ha => by
    rw [w513227] at ha
    refine LinearMap.eqOn_span ?_ ha
    rintro _ ⟨l, hl, rfl⟩
    simp [φ, show l < d by simpa using hl]
  have high : ∀ a ∈ supported F F {l | ¬l < d}, φ a = a := fun a ha => by
    rw [supported_eq_span_single] at ha
    refine LinearMap.eqOn_span (g := LinearMap.id) ?_ ha
    rintro _ ⟨l, hl, rfl⟩
    simp [φ, show ¬l < d from hl]
  rw [span_image_eq_map_linearCombination] at hs
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun a ha => by
    obtain ⟨x, hx, y, hy, rfl⟩ := w528022 d a
    rw [map_add, low x hx, high y hy] at ha
    have hy0 : y = 0 := w461876 (d := d) (by
      rw [eq_neg_of_add_eq_zero_right ha]
      exact neg_mem (hs.le ⟨x, hx, rfl⟩)) hy
    rw [hy0, add_zero] at ha ⊢
    exact linearIndepOn_iff.1 hb x hx ha
  have surj : Function.Surjective φ := fun a => by
    obtain ⟨x, hx, y, hy, rfl⟩ := w528022 d a
    obtain ⟨x', hx', rfl⟩ := hs.ge hx
    exact ⟨x' + y, by rw [map_add, low x' hx', high y hy]⟩
  have fix : ∀ l, d ≤ l → φ (single l 1) = single l 1 := fun l hl => high _ (single_mem_supported F 1 hl.not_gt)
  have val : ∀ l < d, φ (single l 1) = b l := fun l hl => by simp [φ, hl]
  refine ⟨⟨LinearEquiv.ofBijective φ ⟨inj, surj⟩, eventually_atTop.2 ⟨d, fix⟩⟩, ⟨fix, fun l hl => ?_⟩, val⟩
  refine w094216.1 (hs.le ⟨single l 1, w164886 (Finset.mem_range.2 hl), ?_⟩)
  exact (low _ (w164886 (Finset.mem_range.2 hl))).symm

private theorem v230108 {V : Type} [AddCommGroup V] [Module F V] {t : Set V} (ht : LinearIndepOn F id t)
    {S : Submodule F V} (h : t ⊆ S) : ∃ t', t ⊆ t' ∧ LinearIndepOn F id t' ∧ span F t' = S :=
  let ⟨t', h₁, h₂, h₃, h₄⟩ := exists_linearIndepOn_id_extension ht h
  ⟨t', h₂, h₄, le_antisymm (span_le.2 h₁) h₃⟩

private theorem w609766 {V : Type} [AddCommGroup V] [Module F V] (S S' : Submodule F V) :
    ∃ t t' : Set V, LinearIndepOn F id (t ∪ t') ∧ span F t = S ∧ span F t' = S' := by
  obtain ⟨t₀, -, i₀, h₀⟩ := v230108 (S := S ⊓ S') (linearIndepOn_empty F id) (Set.empty_subset _)
  obtain ⟨t, ht, i, h⟩ := v230108 i₀ (S := S) (subset_span.trans (h₀.le.trans inf_le_left))
  obtain ⟨t', ht', i', h'⟩ := v230108 i₀ (S := S') (subset_span.trans (h₀.le.trans inf_le_right))
  refine ⟨t, t', ?_, h, h'⟩
  have e : t ∪ t' = t ∪ (t' \ t₀) := by grind
  rw [e]
  refine i.id_union (i'.mono Set.sdiff_subset) (disjoint_def.2 fun x hx hx' => ?_)
  have hd := (linearIndepOn_union_iff (v := id) (s := t₀) (t := t' \ t₀) Set.disjoint_sdiff_right).1
    (by rwa [Set.union_sdiff_cancel ht'])
  simp only [Set.image_id] at hd
  exact disjoint_def.1 hd.2.2 x (h₀.ge ⟨h.le hx, h'.le (span_mono Set.sdiff_subset hx')⟩) hx'

theorem w442845 {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ v657442 F (Finset.range d))
    (h' : S' ≤ v657442 F (Finset.range d)) : ∃ (g : w666990 F) (s s' : Finset ℕ), w666990.w231743 g d ∧ s ⊆ Finset.range d ∧
      s' ⊆ Finset.range d ∧ S = (v657442 F s).map g.1.toLinearMap ∧ S' = (v657442 F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t, t', ind, rfl, rfl⟩ := w609766 S S'
  obtain ⟨u, hu, w542239, w592866⟩ := v230108 ind (S := v657442 F (Finset.range d))
    (Set.union_subset (subset_span.trans h) (subset_span.trans h'))
  have : Finite ((fun l => single l (1 : F)) '' (Finset.range d : Set ℕ)) := Set.toFinite _
  have fin : Finite u := LinearIndependent.finite_of_le_span_finite _ w542239 _ (by
    rw [← w513227, ← w592866]
    rintro _ ⟨x, rfl⟩
    exact subset_span x.2)
  have card : (Finset.range d : Set ℕ).encard = u.encard := by
    lift u to Finset (ℕ →₀ F) using Set.toFinite u
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, ← finrank_span_finset_eq_card w542239, w592866,
      w474599]
  obtain ⟨b, hb⟩ := (Finset.finite_toSet _).exists_bijOn_of_encard_eq card
  obtain ⟨g, hg, val⟩ := w345160 (b := b)
    (LinearIndepOn.comp_of_image (v := id) (hb.image_eq ▸ w542239) hb.injOn) (hb.image_eq ▸ w592866)
  have key : ∀ v ⊆ u, span F v = (v657442 F ((Finset.range d).filter (b · ∈ v))).map g.1.toLinearMap := fun v w573381 => by
    rw [w513227, map_span, Set.image_image]
    refine congrArg _ (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
    · obtain ⟨l, hl, rfl⟩ := hb.surjOn (w573381 hx)
      exact ⟨l, by simpa using ⟨by simpa using hl, hx⟩, val l (by simpa using hl)⟩
    · rintro ⟨l, hl, rfl⟩
      have hl : l < d ∧ b l ∈ v := by simpa using hl
      exact Set.mem_of_eq_of_mem (val l hl.1) hl.2
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _, key t (Set.subset_union_left.trans hu),
    key t' (Set.subset_union_right.trans hu)⟩
end Field

end w357961.w080701.w703576
