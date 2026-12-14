module

public import P.M53186
public import P.M05139

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : w234091 p j} {s s' : Finset ℕ} {w053045 w815867 : Submodule (ZMod p) (v954643 p)}

namespace w703576
theorem v847862 (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def v500975 : w234091 p j →* w666990 (ZMod p) := (w045009 (p := p) (n := j)).choose
theorem w062165 (g : w234091 p j) (a : w617383 p j) : (v500975 g).1 (w135277 a) = w135277 (g.1 a) :=
  (w045009 (p := p) (n := j)).choose_spec.2.1 g a
theorem v768555 {h : w666990 (ZMod p)} (hh : w666990.w231743 h d) : ∃ g : w234091 p j, v500975 g = h ∧ w666990.w231743 g d :=
  (w045009 (p := p) (n := j)).choose_spec.2.2 h d hh

theorem w903274 (n : ℕ) : w117678 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [w117678, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem w582879 (x : ZMod p) : w117678 p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [w903274, ZMod.natCast_zmod_val]
theorem w667778 (a : w617383 p j) (l : ℕ) : w135277 a l = w117678 p 0 (a l) := rfl
theorem w688438 (l : ℕ) : w135277 (v663444 l : w617383 p j) = Finsupp.single l 1 := by
  rw [w135277, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), w903274, Nat.cast_one]
theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b := Finsupp.ext fun _ => w142077 _ _
theorem w740991 (c : ZMod (p ^ (j + 1))) (a : w617383 p j) : w135277 (c • a) = w117678 p 0 c • w135277 a :=
  Finsupp.ext fun _ => w197875 _ _
theorem w960197 : Function.Surjective (w135277 : w617383 p j → v954643 p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => w582879 (v l)⟩
theorem w871193 {a : w617383 p j} (h : a.support ⊆ s) : w135277 a ∈ v657442 (ZMod p) s :=
  w094216.2 (Finsupp.support_mapRange.trans h)
theorem w744043 (g : w234091 p j) (l : ℕ) : (v500975 g).1 (Finsupp.single l 1) = w135277 (v099498 g l) := by
  rw [← w062165, w688438]
theorem w479567 (g : w234091 p j) (l : ℕ) : w135277 (v099498 g l) ≠ 0 := by
  rw [← w744043]
  simp
theorem w167116 (hg : w666990.w231743 g d) : w666990.w231743 (v500975 g) d :=
  ⟨fun l hl => by rw [w744043, v099498, hg.1 l hl, w688438],
    fun l hl => by rw [w744043]; exact w094216.1 (w871193 (hg.2 l hl))⟩
theorem w237055 {d d' : ℕ} (h : d ≤ d') : w691908 p d ≤ w691908 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem w843743 : v976633 g s d w053045 ↔
    w666990.w231743 g d ∧ s ⊆ Finset.range d ∧ w053045 = (v657442 (ZMod p) s).map (v500975 g).1.toLinearMap := by
  simp only [v976633, w513227, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, w744043]
theorem w790139 (hg : w666990.w231743 g d) : v976633 g (Finset.range d) d (w691908 p d) :=
  w843743.2 ⟨hg, subset_rfl, (w527341 (w167116 hg)).symm⟩
theorem w621527 (hg : w666990.w231743 g d) : v976633 g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem w835021 (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) :
    v976633 g {i} d (Submodule.span (ZMod p) {w135277 (v099498 g i)}) := ⟨hg, by simpa using hi, by simp⟩
end w703576
open w703576

namespace v976633
theorem v838618 (h : v976633 g s d w053045) : Module.finrank (ZMod p) w053045 = s.card := by
  rw [(w843743.1 h).2.2, LinearEquiv.finrank_map_eq, w474599]
theorem mono (h : v976633 g s d w053045) {d' : ℕ} (hd : d ≤ d') : v976633 g s d' w053045 :=
  ⟨w185742 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem v479243 (h : v976633 g s d w053045) (h' : v976633 g s' d w815867) : v976633 g (s ∪ s') d (w053045 ⊔ w815867) := by
  refine w843743.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(w843743.1 h).2.2, (w843743.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem v467638 (h : v976633 g s d w053045) (h' : v976633 g s' d w815867) : v976633 g (s ∩ s') d (w053045 ⊓ w815867) := by
  refine w843743.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(w843743.1 h).2.2, (w843743.1 h').2.2, ← Submodule.map_inf _ (v500975 g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : v976633 g s d w053045) (hg : w666990.w231743 g' d) (e : ∀ a, w135277 a ∈ w053045 ↔ w135277 (g'.1 a) ∈ w815867) :
    v976633 (g' * g) s d w815867 := by
  refine w843743.2 ⟨w051850 hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := w960197 (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (w843743.1 h).2.2, ← w062165, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (v500975 g').1.injective.eq_iff.symm
end v976633

theorem w875637 {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d : ℕ} (h : w053045 ≤ w691908 p d) (h' : w815867 ≤ w691908 p d) :
    ∃ (g : w234091 p j) (s s' : Finset ℕ), v976633 g s d w053045 ∧ v976633 g s' d w815867 ∧ v976633 g (s ∪ s') d (w053045 ⊔ w815867) ∧
      v976633 g (s ∩ s') d (w053045 ⊓ w815867) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := w442845 h h'
  obtain ⟨g, rfl, hg⟩ := v768555 (j := j) hk
  have a := w843743.2 ⟨hg, hs, e⟩
  have a' := w843743.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.v479243 a', a.v467638 a'⟩
theorem w116988 {w053045 : Submodule (ZMod p) (v954643 p)} {d : ℕ} (h : w053045 ≤ w691908 p d) :
    ∃ (g : w234091 p j) (s : Finset ℕ), v976633 g s d w053045 :=
  let ⟨g, s, _, a, _⟩ := w875637 (j := j) h h
  ⟨g, s, a⟩

namespace w703576
theorem w954484 (h : w053045 ≤ w691908 p d) {a : w617383 p j} (ha : w135277 a ≠ 0) (w437290 : a.support ⊆ Finset.range d) :
    ∃ (g : w234091 p j) (s : Finset ℕ) (i : ℕ), v976633 g s d w053045 ∧ i < d ∧ v099498 g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := w875637 (j := j) (w815867 := Submodule.span (ZMod p) {w135277 a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (w871193 w437290)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.v838618.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {w135277 a} = Submodule.span (ZMod p) {w135277 (v099498 g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have w573381 : w135277 v = c • Finsupp.single i 1 := (v500975 g).1.injective (by rw [w062165, map_smul, w744043, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - v663444 i)) := by
    have : w117678 p 0 (v i) = c := by simpa [w667778] using congrArg (· i) w573381
    rw [w791363]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v663444 l : w617383 p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := w269636 _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : w666990.w231743 k d := w250638 _ _ fin
    (sub_mem (w337071 hs.1 (w094216.2 w437290)) (w164886 (Finset.mem_range.2 hi)))
  have self : v099498 (g * k) i = g.1 v := congrArg g.1 (by simp [k, w539349])
  have other : ∀ l ≠ i, v099498 (g * k) l = v099498 g l := fun l hl => congrArg g.1 (by
    simp [k, w539349, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨w051850 hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem w227578 (h : v976633 g s d w053045) (h' : v976633 g' s' d w053045) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → w117678 p 0 (M α β) = 0) ∧
      ∀ α, v099498 g' (π α) = ∑ β, M α β • v099498 g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.v838618, ← h'.v838618])
  have hk := w051850 (w435398 h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, w908931 hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : w135277 (v099498 g' (e.extendSubtype α)) ∈ w053045 :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (w843743.1 h).2.2.le mem
    rw [v099498, ← back, ← w062165] at ex
    rw [(v500975 g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (w094216.1 hx hm)
  · rw [v099498, ← back, w431203 (w305617 hk (w164886 (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem w297253 {φ : w042895 p} (hφ : w736061 p φ) : ∃ (g : w234091 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, v099498 g l = v663444 l) ∧ v099498 g i = v663444 i ∧
    (∀ l, (v099498 g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → v976633 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ w691908 p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (v663444 l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (v663444 l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (v663444 i) = 0 := by simp [hψ, c]
  have w278090 : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (v663444 l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := w269636 ψ (v663444 i) (by simp [self]) (eventually_atTop.2 ⟨_, w278090 _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, v099498 g l = v663444 l + ψ (v663444 l) • v663444 i := fun l => w539349 _ _ _
  have gi : v099498 g i = v663444 i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact w094216.1 (add_mem (w164886 (by simp)) (Submodule.smul_mem _ _ (w164886 (by simp))))
  have w660186 : w666990.w231743 g d := w250638 _ _ (w278090 d hd) (w164886 (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((v500975 g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (v500975 g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((v500975 g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [w744043, hg, w486378, w740991, w688438, w688438, hψ, w582879, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine w843743.2 ⟨w660186, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (v500975 g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, w094216.2 (Finset.subset_erase.2 ⟨w094216.1 (w337071 (w167116 w660186) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (v500975 g).1.injective e
    have := Finset.subset_erase.1 (w094216.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, w305617 (w167116 w660186) (w094216.2 this.1)⟩
end w703576

end w357961.w080701
