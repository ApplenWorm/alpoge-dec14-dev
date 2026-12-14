module

public import P.M46263

public import P.M05139

namespace w357961.w534253.w357961.w080701.w703576
export _root_.w357961.w080701.w703576 (w269636 w539349 w431203 w442845 w474599 w250638)
export _root_.w357961.w080701.w703576 (w435398 w305617 w185742 w051850 w908931 w527341)
export _root_.w357961.w080701.w703576 (w094216 w164886 v657442 w513227)
end w357961.w534253.w357961.w080701.w703576
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w045009)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : w234091 p j} {s s' : Finset ℕ}
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)}

namespace w703576
open _root_.w357961.w080701.w703576

theorem v847862 (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def v500975 : w234091 p j →* w666990 (ZMod p) := (w045009 (p := p) (n := j)).choose

private theorem w589191 : Function.Surjective (v500975 (p := p) (j := j)) ∧
    (∀ (g : w234091 p j) a, (v500975 g).1 (w135277 a) = w135277 (g.1 a)) ∧
    ∀ h m, w666990.w231743 h m → ∃ g : w234091 p j, v500975 g = h ∧ w666990.w231743 g m :=
  (w045009 (p := p) (n := j)).choose_spec

theorem w062165 (g : w234091 p j) (a : w617383 p j) : (v500975 g).1 (w135277 a) = w135277 (g.1 a) :=
  w589191.2.1 g a

theorem v768555 {h : w666990 (ZMod p)} (hh : w666990.w231743 h d) :
    ∃ g : w234091 p j, v500975 g = h ∧ w666990.w231743 g d :=
  w589191.2.2 h d hh

theorem w903274 (n : ℕ) : w117678 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [w117678, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem w582879 (x : ZMod p) : w117678 p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [w903274, ZMod.natCast_zmod_val]

theorem w667778 (a : w617383 p j) (l : ℕ) : w135277 a l = w117678 p 0 (a l) := rfl

theorem w688438 (l : ℕ) : w135277 (v663444 l : w617383 p j) = Finsupp.single l 1 := by
  ext m; rw [w667778, v663444, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact_mod_cast w903274 (p := p) (j := j) 1
  · exact_mod_cast w903274 (p := p) (j := j) 0

theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b := by
  ext l; simp only [w667778, Finsupp.add_apply, w142077]

theorem w740991 (c : ZMod (p ^ (j + 1))) (a : w617383 p j) :
    w135277 (c • a) = w117678 p 0 c • w135277 a := by
  ext l; simp only [w667778, Finsupp.smul_apply, smul_eq_mul, w197875]

private theorem w357185 (a b : w617383 p j) : w135277 (a - b) = w135277 a - w135277 b :=
  eq_sub_of_add_eq (by rw [← w486378, sub_add_cancel])

theorem w960197 : Function.Surjective (w135277 : w617383 p j → v954643 p) := fun x =>
  ⟨x.mapRange (fun c => (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [w667778, Finsupp.mapRange_apply, w582879]⟩

theorem w871193 {a : w617383 p j} (h : a.support ⊆ s) : w135277 a ∈ v657442 (ZMod p) s :=
  w094216.2 (Finsupp.support_mapRange.trans h)

theorem w744043 (g : w234091 p j) (l : ℕ) :
    (v500975 g).1 (Finsupp.single l 1) = w135277 (v099498 g l) := by
  rw [← w688438, w062165]

theorem w479567 (g : w234091 p j) (l : ℕ) : w135277 (v099498 g l) ≠ 0 := by
  rw [← w744043, LinearEquiv.map_ne_zero_iff]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem w167116 (hg : w666990.w231743 g d) : w666990.w231743 (v500975 g) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [w744043, v099498, hg.1 l hl, ← v663444, w688438]
  · rw [w744043]
    exact Finsupp.support_mapRange.trans (hg.2 l hl)

theorem w237055 {d d' : ℕ} (h : d ≤ d') : w691908 p d ≤ w691908 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

private theorem w694229 (g : w234091 p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => w135277 (v099498 g l)) '' s) =
      (v657442 (ZMod p) s).map (v500975 g).1.toLinearMap := by
  rw [w513227, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => (w744043 g l).symm)

theorem w843743 : v976633 g s d w053045 ↔
    w666990.w231743 g d ∧ s ⊆ Finset.range d ∧ w053045 = (v657442 (ZMod p) s).map (v500975 g).1.toLinearMap := by
  rw [v976633, w694229]

theorem w790139 (hg : w666990.w231743 g d) : v976633 g (Finset.range d) d (w691908 p d) :=
  w843743.2 ⟨hg, subset_rfl, (w527341 (w167116 hg)).symm⟩

theorem w621527 (hg : w666990.w231743 g d) : v976633 g ∅ d ⊥ :=
  ⟨hg, Finset.empty_subset _, by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]⟩

theorem w835021 (hg : w666990.w231743 g d) {i : ℕ} (hi : i < d) :
    v976633 g {i} d (Submodule.span (ZMod p) {w135277 (v099498 g i)}) :=
  ⟨hg, Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi), by
    rw [Finset.coe_singleton, Set.image_singleton]⟩

end w703576

open w703576

namespace v976633

theorem v838618 (h : v976633 g s d w053045) : Module.finrank (ZMod p) w053045 = s.card := by
  obtain ⟨-, -, rfl⟩ := w843743.1 h
  rw [LinearEquiv.finrank_map_eq, w474599]

theorem mono (h : v976633 g s d w053045) {d' : ℕ} (hd : d ≤ d') : v976633 g s d' w053045 :=
  ⟨w185742 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩

theorem v479243 (h : v976633 g s d w053045) (h' : v976633 g s' d w815867) :
    v976633 g (s ∪ s') d (w053045 ⊔ w815867) :=
  ⟨h.1, Finset.union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, Finset.coe_union, Set.image_union, Submodule.span_union]⟩

theorem v467638 (h : v976633 g s d w053045) (h' : v976633 g s' d w815867) :
    v976633 g (s ∩ s') d (w053045 ⊓ w815867) := by
  obtain ⟨hg, hs, rfl⟩ := w843743.1 h
  obtain ⟨-, -, rfl⟩ := w843743.1 h'
  refine w843743.2 ⟨hg, Finset.inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (v500975 g).1.injective, v657442, v657442, v657442, Finset.coe_inter,
    Finsupp.supported_inter]

theorem move (h : v976633 g s d w053045) (hg : w666990.w231743 g' d)
    (e : ∀ a, w135277 a ∈ w053045 ↔ w135277 (g'.1 a) ∈ w815867) : v976633 (g' * g) s d w815867 := by
  refine ⟨w051850 hg h.1, h.2.1, ?_⟩
  have key : w815867 = w053045.map (v500975 g').1.toLinearMap := by
    ext w
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, ha⟩ := w960197 (j := j) ((v500975 g').1.symm w)
    have hw : w = w135277 (g'.1 a) := by rw [← w062165, ha, LinearEquiv.apply_symm_apply]
    rw [← ha, e a, hw]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => w062165 g' (v099498 g l))

end v976633

theorem w875637 {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d : ℕ} (h : w053045 ≤ w691908 p d)
    (h' : w815867 ≤ w691908 p d) :
    ∃ (g : w234091 p j) (s s' : Finset ℕ), v976633 g s d w053045 ∧ v976633 g s' d w815867 ∧
      v976633 g (s ∪ s') d (w053045 ⊔ w815867) ∧ v976633 g (s ∩ s') d (w053045 ⊓ w815867) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := w442845 h h'
  obtain ⟨g, rfl, hg⟩ := v768555 (j := j) hk
  have hA := w843743.2 ⟨hg, hs, rfl⟩; have hA' := w843743.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.v479243 hA', hA.v467638 hA'⟩

theorem w116988 {w053045 : Submodule (ZMod p) (v954643 p)} {d : ℕ} (h : w053045 ≤ w691908 p d) :
    ∃ (g : w234091 p j) (s : Finset ℕ), v976633 g s d w053045 :=
  let ⟨g, s, _, hA, _⟩ := w875637 (j := j) h h; ⟨g, s, hA⟩

namespace w703576
open _root_.w357961.w080701.w703576

private theorem w531106 (s : Finset ℕ) : FiniteDimensional (ZMod p) (v657442 (ZMod p) s) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] w531106

theorem w954484 (h : w053045 ≤ w691908 p d) {a : w617383 p j} (ha : w135277 a ≠ 0)
    (w437290 : a.support ⊆ Finset.range d) :
    ∃ (g : w234091 p j) (s : Finset ℕ) (i : ℕ), v976633 g s d w053045 ∧ i < d ∧ v099498 g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    w875637 (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (w871193 w437290))
  obtain ⟨i, rfl⟩ : ∃ i, s' = {i} := by
    rw [← Finset.card_eq_one, ← hA'.v838618, finrank_span_singleton ha]
  have hi : i < d := Finset.mem_range.1 (hA'.2.1 (Finset.mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • w135277 (v099498 g₀ i) = w135277 a := by
    have h2 := hA'.2.2; rw [Finset.coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v : w617383 p j := (g₀⁻¹).1 a with w573381
  have hav : g₀.1 v = a := g₀.1.apply_symm_apply a
  have hbv : w135277 v = c • Finsupp.single i 1 := by
    rw [w573381, ← w062165, ← hc, map_smul, w062165, ← w688438]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact ha hc.symm
  have w731994 : w117678 p 0 (v i) = c := by simpa [w667778] using congrArg (· i) hbv
  set w : w617383 p j := v - v663444 i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (w617383 p j) := Finsupp.lapply i with w712321
  have hunit : IsUnit (1 + ψ w) := by
    rw [w712321, Finsupp.lapply_apply, hw, Finsupp.sub_apply, v663444, Finsupp.single_eq_same,
      add_sub_cancel]
    exact (w791363 _).2 (w731994 ▸ hc0)
  have w774950 : ∀ l, l ≠ i → ψ (Finsupp.single l 1) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn => w774950 n (by omega)⟩
  have w721472 : w ∈ v657442 (ZMod (p ^ (j + 1))) (Finset.range d) := Submodule.sub_mem _
    (w305617 (w435398 hA.1) (w094216.2 w437290)) (w164886 (Finset.mem_range.2 hi))
  set m : w234091 p j := w269636 ψ w hunit hψ
  have hm : w666990.w231743 m d := w250638 hunit hψ (fun l hl => w774950 l (by omega)) w721472
  have w978027 : ∀ x, m.1 x = x + ψ x • w := w539349 hunit hψ
  have hbw : w135277 w = (c - 1) • Finsupp.single i 1 := by
    rw [hw, w357185, hbv, w688438, sub_smul, one_smul]
  have w165152 : ∀ x ∈ v657442 (ZMod p) s, (v500975 m).1 x ∈ v657442 (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := w960197 (j := j) x
    rw [w062165, w978027, w486378, w740991, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (w164886 his))
    · have w521748 : w135277 b i = 0 := Finsupp.notMem_support_iff.1 fun h => his (w094216.1 hx h)
      have : w117678 p 0 (ψ b) = 0 := by rw [w712321, Finsupp.lapply_apply, ← w667778, w521748]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have w217862 : (v657442 (ZMod p) s).map (v500975 m).1.toLinearMap = v657442 (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 w165152)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, w843743.2 ⟨w051850 hA.1 hm, hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(w843743.1 hA).2.2]
    conv_lhs => rw [← w217862]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (v663444 i)) = a
    rw [w978027, show ψ (v663444 i) = 1 from Finsupp.single_eq_same, one_smul, hw, add_sub_cancel, hav]

private theorem v378007 {d : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range d) :
    (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s).card = s.card :=
  Finset.card_bij (fun α _ => (α : ℕ)) (fun _ hα => (Finset.mem_filter.1 hα).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun l hl => ⟨⟨l, Finset.mem_range.1 (h hl)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩)

private theorem w747875 {d : ℕ} {s s' : Finset ℕ} (h : s ⊆ Finset.range d)
    (h' : s' ⊆ Finset.range d) (hc : s.card = s'.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s := by
  classical
  have e1 : Fintype.card {α : Fin d // (α : ℕ) ∈ s} =
      Fintype.card {α : Fin d // (α : ℕ) ∈ s'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, v378007 h, v378007 h', hc]
  have e2 : Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s} = Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s'} :=
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, e1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq e1) (Fintype.equivOfCardEq e2), fun α => ?_⟩
  by_cases hα : (α : ℕ) ∈ s
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e1 ⟨α, hα⟩).2
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e2 ⟨α, hα⟩).2

theorem w227578 (h : v976633 g s d w053045) (h' : v976633 g' s' d w053045) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → w117678 p 0 (M α β) = 0) ∧
      ∀ α, v099498 g' (π α) = ∑ β, M α β • v099498 g β := by
  obtain ⟨π, hπ⟩ := w747875 h.2.1 h'.2.1 (h.v838618.symm.trans h'.v838618)
  have hIn : w666990.w231743 (g⁻¹ * g') d := w051850 (w435398 h.1) h'.1
  refine ⟨π, _, w908931 hIn π, hπ, fun α β hα hβ => ?_, fun α => ?_⟩
  · have hmem : w135277 (v099498 g' (π α)) ∈ w053045 :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, Finset.mem_coe.2 ((hπ α).2 hα), rfl⟩
    obtain ⟨y, hy, w754174⟩ := (w843743.1 h).2.2 ▸ hmem
    have w418967 : w135277 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) = y := by
      show w135277 ((g⁻¹).1 (v099498 g' (π α))) = y
      rw [← w062165, ← w754174, LinearEquiv.coe_coe, map_inv]
      exact (v500975 g).1.symm_apply_apply y
    show w135277 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) β = 0
    rw [w418967]
    exact Finsupp.notMem_support_iff.1 fun hb => hβ (w094216.1 hy hb)
  · have hx := w431203
      (w305617 hIn (w164886 (R := ZMod (p ^ (j + 1))) (Finset.mem_range.2 (π α).2)))
    calc v099498 g' (π α) = g.1 ((g⁻¹ * g').1 (v663444 (π α))) := (g.1.apply_symm_apply _).symm
      _ = _ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => map_smul _ _ _

theorem w297253 {φ : w042895 p} (hφ : w736061 p φ) :
    ∃ (g : w234091 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, v099498 g l = v663444 l) ∧ v099498 g i = v663444 i ∧
    (∀ l, (v099498 g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d →
      v976633 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ w691908 p d) := by
  classical
  obtain ⟨w018247, hfin⟩ := hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  set t := (Finset.range N).filter fun l => φ (Finsupp.single l 1) ≠ 0 with ht
  have hmem : ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 := fun l => by
    rw [ht, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨not_le.1 fun hl => h (hN l hl), h⟩⟩
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine w018247 (Finsupp.basisSingleOne.ext fun l => ?_)
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact not_not.1 fun h => by simpa [h0] using (hmem l).2 h
  have w096076 : φ (Finsupp.single i 1) ≠ 0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l =>
    ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have w005232 : ∀ l, l ≠ i →
      c l = ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : _) :=
    fun l hl => Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl => by
    rw [w005232 l fun h => hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl), neg_zero, zero_div,
      ZMod.val_zero, Nat.cast_zero]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (w617383 p j) := Finsupp.linearCombination _ c with w712321
  have hψs : ∀ l, ψ (Finsupp.single l 1) = c l := fun l => by
    rw [w712321, Finsupp.linearCombination_single, one_smul]
  have hunit : IsUnit (1 + ψ (v663444 i)) := by rw [v663444, hψs, hci, add_zero]; exact isUnit_one
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => by
      rw [hψs, hc0 n fun h => (hmem n).1 h (hN n hn)]⟩
  set g : w234091 p j := w269636 ψ (v663444 i) hunit hψ
  have hfr : ∀ l, v099498 g l = v663444 l + c l • v663444 i := fun l => by rw [v099498, w539349, v663444, hψs]
  have w485399 : v099498 g i = v663444 i := by rw [hfr, hci, zero_smul, add_zero]
  have hsupp : ∀ l, (v099498 g l).support ⊆ {l, i} := fun l => by
    rw [hfr]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp))
  refine ⟨g, i, t, hi, hmem, fun l hl => ?_, w485399, hsupp, fun d htd => ?_⟩
  · rw [hfr, hc0 l hl, zero_smul, add_zero]
  have w759487 : i < d := Finset.mem_range.1 (htd hi)
  have hIn : w666990.w231743 g d := w250638 hunit hψ
    (fun l hl => by rw [hψs, hc0 l fun h => by have := Finset.mem_range.1 (htd h); omega])
    (w164886 (Finset.mem_range.2 w759487))
  refine ⟨hIn, Finset.erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (w691908 p d) := w531106 _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
    refine ⟨?_, w871193 ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, w486378, w740991, w688438, v663444, w688438, w005232 l hl'.1, w582879, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [Finset.insert_subset_iff, Finset.mem_range.1 hl'.2, w759487]
  · have hlt : LinearMap.ker φ ⊓ w691908 p d < w691908 p d := lt_of_le_of_ne inf_le_right fun h =>
      w096076 (show Finsupp.single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ w691908 p d by
        rw [h]; exact w164886 (Finset.mem_range.2 w759487)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (w691908 p d) = d := by
      rw [show w691908 p d = v657442 (ZMod p) (Finset.range d) from rfl, w474599, Finset.card_range]
    rw [w694229, LinearEquiv.finrank_map_eq, w474599,
      Finset.card_erase_of_mem (Finset.mem_range.2 w759487), Finset.card_range]
    omega

end w703576

end w357961.w534253.w357961.w080701
