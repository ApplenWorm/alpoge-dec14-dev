module
public import P.M37107

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace w883580.Field
namespace w275264

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def w518412 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q w962158 : ℕ} (x : w778835 D q) (y : w778835 D w962158) : 𝓞 L :=
  w136914 b x - π * w136914 b y

def v049779 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q w962158 : ℕ} (x : w778835 D q)
    (y : w778835 D w962158) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => b.repr (w518412 b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (w518412 b π x y))

def w957533 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω w962158 t : ℕ) {q : ℕ} (x : w778835 D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → w136914 b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      w136914 b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < w962158

namespace w978622

theorem w423210 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ w578033 b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold w578033
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h : b.repr (b.equivFun.symm f) j = f j := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact hf j
  · intro h
    refine ⟨b.equivFun z, fun j => ?_, b.equivFun.symm_apply_apply z⟩
    rw [Module.Basis.equivFun_apply]
    exact h j

theorem w005603 {r v Ω : ℤ} (w976298 : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) w976298).mp ⟨rfl, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ w976298.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem w688931 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ w154501 b u := by
  have h : (b.repr u j).natAbs ≤ w154501 b u :=
    Finset.le_sup (f := fun j => (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem w034416 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : w154501 b u ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  have hj := h j
  rw [Int.abs_eq_natAbs] at hj
  exact_mod_cast hj

theorem w633406 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {w962158 : ℕ} [NeZero w962158] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < w962158) : w136914 b (w909024 b w962158 w) = w := by
  refine b.ext_elem fun j => ?_
  rw [w577046]
  simp only [w909024]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem w999614 {w962158 : ℕ} [NeZero w962158] (j : D) (S : Finset (ZMod w962158)) :
    (Finset.univ.filter fun y : w778835 D w962158 => y j ∈ S).card * w962158 = S.card * w962158 ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y : w778835 D w962158 => y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D => (Finset.univ : Finset (ZMod w962158))) j S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h k
      rw [Function.update_apply]
      split_ifs with hk
      · subst hk
        exact h
      · exact Finset.mem_univ _
    · intro h
      simpa using h j
  have h2 : ∀ k, (Function.update (fun _ : D => (Finset.univ : Finset (ZMod w962158))) j S k).card =
      if k = j then S.card else w962158 := by
    intro k
    rw [Function.update_apply]
    split_ifs
    · rfl
    · rw [Finset.card_univ, ZMod.card]
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : D => k = j) = {j} := by
    ext k
    simp
  have hf2 : (Finset.univ.filter fun k : D => ¬ k = j).card = Fintype.card D - 1 := by
    rw [Finset.filter_not, hf1, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
  rw [hf1, hf2, Finset.card_singleton, pow_one]
  have hd : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

theorem w719973 (w962158 : ℕ) [NeZero w962158] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod w962158)).filter fun k => (k.val : ℝ) < r ∨ (w962158 : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) < r + 1 := hm ▸ Nat.ceil_lt_add_one hr
  have w304552 : r ≤ (m : ℝ) := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod w962158)).filter
      fun k => (k.val : ℝ) < r ∨ (w962158 : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (w962158 - m) w962158 := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      have : (k.val : ℝ) < m := lt_of_lt_of_le h w304552
      exact_mod_cast this
    · right
      have h' : (w962158 : ℝ) ≤ k.val + m := by linarith
      have h'' : w962158 ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective w962158)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (w962158 - m) w962158)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h3 : ((Finset.univ : Finset (ZMod w962158)).filter
      fun k => (k.val : ℝ) < r ∨ (w962158 : ℝ) - r ≤ k.val).card ≤ 2 * m := by omega
  have h4 : (((Finset.univ : Finset (ZMod w962158)).filter
      fun k => (k.val : ℝ) < r ∨ (w962158 : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast h3
  linarith

end w978622

theorem w458823 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : w358406 b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (w577662 : 𝔫 ≠ ⊥) (w761613 : 𝔫 ≤ Ideal.span {π}) {w283858 : ℝ}
    (w201026 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ w283858) (w631676 : 1 ≤ w283858) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (w035593 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * w283858 ≤ t) (w714837 : 2 * t < Ω) {q w962158 : ℕ} [NeZero w962158] (x : w778835 D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let w838929 : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ w838929 ∧
      (∀ l, w957533 b π 𝔫 Ω w962158 t x l →
        s ≤ (Finset.univ.filter fun y : w778835 D w962158 => v049779 b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : w778835 D w962158 => v049779 b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ w838929) ∧
      (((Finset.univ.filter fun y : w778835 D w962158 =>
          ¬ w957533 b π 𝔫 Ω w962158 t x (v049779 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / w962158 * (w962158 : ℝ) ^ Fintype.card D := by
  intro s w838929
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have w595136 : Ideal.absNorm 𝔫 ≠ 0 := fun h => w577662 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero w595136
  have w976298 : 0 < Ω := by omega
  have w944511 : (0 : ℤ) < Ω := by exact_mod_cast w976298
  have w297601 : (2 : ℝ) * t < Ω := by exact_mod_cast w714837
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have w736295 : w283858 ≤ t := by nlinarith
  have hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left w201026 (by linarith)) ht
  have hR1 : 1 ≤ R := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h => hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have w744165 : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (Ideal.absNorm 𝔫 : ℝ)
        = ((Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D)) ^ Fintype.card D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
            inv_mul_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ Fintype.card D := pow_le_pow_left₀ h0 (by linarith) _
  have hAB : (t : ℝ) ^ Fintype.card D + ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
    rw [hk, pow_succ, pow_succ, pow_succ]
    have p1 : ((Ω : ℝ) - 2 * t) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ w846707 (by linarith) k
    have w093010 : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    have w087246 := mul_le_mul_of_nonneg_right p2 w846707
    have w105579 := mul_le_mul_of_nonneg_right p1 hB0
    have w358612 : ((Ω : ℝ) + 2 * t) ^ k * ((t : ℝ) + ((Ω : ℝ) - 2 * t)) ≤
        ((Ω : ℝ) + 2 * t) ^ k * ((Ω : ℝ) + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) w093010
    nlinarith
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (pow_pos (by linarith) _) hN)
  have hsa : (s : ℝ) ≤ w838929 := by
    have w658115 : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (pow_nonneg hB0 _) hN.le)
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ w838929 := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold w957533 at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : w778835 D w962158 => v049779 b π 𝔫 Ω x y = (v, a)).card =
        ((w578033 b (fun j => (Ω : ℤ) * v j) Ω).filter fun z => z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y => w518412 b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [v049779, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(w978622.w423210 b _ Ω _).mpr fun j => ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (w978622.w005603 w944511).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro w223984 _ y2 _ h
        simp only [w518412] at h
        have h' : π * w136914 b w223984 = π * w136914 b y2 := by linear_combination -h
        exact w289593 b (mul_left_cancel₀ hπ h')
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have w046396 := (w978622.w423210 b _ Ω z).mp hz'.1
        beta_reduce at w046396
        have w062960 : Ideal.Quotient.mk 𝔫 z = a := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z w062960)
        have hw' : w136914 b x - z = π * w := by rw [← hw]; ring
        have hwb := hg2 z w (fun j => ⟨by linarith [(w046396 j).1], by linarith [(w046396 j).2]⟩) hw'
        have w441784 : w518412 b π x (w909024 b w962158 w) = z := by
          rw [w518412, w978622.w633406 b w hwb]
          linear_combination hw'
        refine ⟨w909024 b w962158 w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), w441784⟩
        simp only [v049779, w441784]
        refine Prod.ext (funext fun j => (w978622.w005603 w944511).mpr (w046396 j)) w062960
    rw [key]
    have w974735 := hb.w748762 w577662 a' (fun j => (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.w993434 w577662 a' (fun j => (Ω : ℤ) * v j) Ω t hct w714837.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr w974735⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have w597749 : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨w508236, w773264⟩ : ∃ w508236 : Finset (ZMod w962158), w508236 = (Finset.univ : Finset (ZMod w962158)).filter
        fun k => (k.val : ℝ) < r ∨ (w962158 : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have w373821 : ∀ y : w778835 D w962158, ¬ w957533 b π 𝔫 Ω w962158 t x (v049779 b π 𝔫 Ω x y) → ∃ j, y j ∈ w508236 := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold w957533
      refine ⟨fun z hz => ?_, fun z w hz hw j => ?_⟩
      · simp only [v049779] at hz
        have h2 := w761613 (Ideal.Quotient.eq.mp hz)
        have e : w136914 b x - z = π * w136914 b y - (z - w518412 b π x y) := by simp only [w518412]; ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [v049779] at hz
        have hmul : π * (w - w136914 b y) = w518412 b π x y - z := by
          simp only [w518412]
          linear_combination -hw
        have w621878 := hb.w620701 hπ w035593 hmul
        have w333658 : w154501 b (w518412 b π x y - z) ≤ Ω + t := by
          refine w978622.w034416 b _ _ fun k => ?_
          have w578897 := (w978622.w005603 w944511 (r := b.repr (w518412 b π x y) k)).mp rfl
          have w053627 := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          push_cast
          constructor <;> linarith [w578897.1, w578897.2, w053627.1, w053627.2]
        have w353545 : (w154501 b (w518412 b π x y - z) : ℝ) ≤ Ω + t := by exact_mod_cast w333658
        have w338332 : (w154501 b (w - w136914 b y) : ℝ) ≤ r := by
          rw [hr]
          calc (w154501 b (w - w136914 b y) : ℝ) ≤ c ^ 3 * R * w154501 b (w518412 b π x y - z) := w621878
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left w353545 (by positivity)
        have hj := (w978622.w688931 b (w - w136914 b y) j).trans w338332
        rw [map_sub, Finsupp.sub_apply, w577046] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [w773264, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (w962158 : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y : w778835 D w962158 =>
        ¬ w957533 b π 𝔫 Ω w962158 t x (v049779 b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j => Finset.univ.filter fun y : w778835 D w962158 => y j ∈ w508236 := by
      intro y hy
      obtain ⟨j, hj⟩ := w373821 y (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have w547519 : (0 : ℝ) < w962158 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w962158)
    have hcol : ∀ j, ((Finset.univ.filter fun y : w778835 D w962158 => y j ∈ w508236).card : ℝ) =
        w508236.card * (w962158 : ℝ) ^ Fintype.card D / w962158 := by
      intro j
      rw [eq_div_iff w547519.ne']
      exact_mod_cast w978622.w999614 j w508236
    have hSc : (w508236.card : ℝ) ≤ 2 * r + 2 := by
      rw [w773264]
      exact w978622.w719973 w962158 hr0
    have hsum : (((Finset.univ.filter fun y : w778835 D w962158 =>
        ¬ w957533 b π 𝔫 Ω w962158 t x (v049779 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (w508236.card * (w962158 : ℝ) ^ Fintype.card D / w962158) := by
      calc (((Finset.univ.filter fun y : w778835 D w962158 =>
            ¬ w957533 b π 𝔫 Ω w962158 t x (v049779 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : w778835 D w962158 => y j ∈ w508236).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (w508236.card * (w962158 : ℝ) ^ Fintype.card D / w962158) := by
            push_cast
            exact Finset.sum_congr rfl fun j _ => hcol j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX : 0 ≤ (w962158 : ℝ) ^ Fintype.card D / w962158 := by positivity
    have w148024 : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left w597749 (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * w508236.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 : (Fintype.card D : ℝ) * w508236.card ≤ c * (2 * r + 2) :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]; ring
      nlinarith
    calc (((Finset.univ.filter fun y : w778835 D w962158 =>
          ¬ w957533 b π 𝔫 Ω w962158 t x (v049779 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (w508236.card * (w962158 : ℝ) ^ Fintype.card D / w962158) := hsum
      _ = (Fintype.card D * w508236.card) * ((w962158 : ℝ) ^ Fintype.card D / w962158) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((w962158 : ℝ) ^ Fintype.card D / w962158) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / w962158 * (w962158 : ℝ) ^ Fintype.card D := by ring

end w275264
end w883580.Field
