import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical


namespace w592434

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (hC : w325526)
include hC

theorem w058150 {P : w877358 k F} {m n : ℤ} {a b : F} (ha : P.v494659 m a) (hb : P.v494659 n b) :
    P.v494659 (m + n) (a * b) := by
  by_cases h0 : a = 0
  · left; simp [h0]
  by_cases h1 : b = 0
  · left; simp [h1]
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  right
  rw [hC.w633397 k F P a b h0 h1]
  omega

theorem w133803 (P : w877358 k F) (c : k) : P.v494659 0 (algebraMap k F c) := by
  by_cases h : c = 0
  · left; simp [h]
  · right; rw [hC.w041664 k F P c h]

theorem w520859 (P : w877358 k F) : P.v494659 0 (1 : F) := by
  simpa using w133803 hC P 1

omit hC [w030724 k F] in
theorem w826404 {P : w877358 k F} {m n : ℤ} {a : F} (h : P.v494659 n a) (hmn : m ≤ n) : P.v494659 m a :=
  h.imp id (fun h => le_trans hmn h)

theorem w621548 {P : w877358 k F} {n : ℤ} {a : F} (h : P.v494659 n a) : P.v494659 n (-a) := by
  have := w058150 hC (w133803 hC P (-1 : k)) h
  simpa using this

theorem w305260 {P : w877358 k F} {n : ℤ} {a b : F} (ha : P.v494659 n a) (hb : P.v494659 n b) :
    P.v494659 n (a - b) := by
  rw [sub_eq_add_neg]; exact hC.w252861 k F P n _ _ ha (w621548 hC hb)

theorem w830022 {P : w877358 k F} {n : ℤ} {a : F} (h : P.v494659 n a) (i : ℕ) :
    P.v494659 (i * n) (a ^ i) := by
  induction i with
  | zero => simpa using w520859 hC P
  | succ i ih =>
    rw [pow_succ]
    convert w058150 hC ih h using 1
    push_cast; ring

theorem w235817 {P : w877358 k F} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.v494659 0 (f i)) : P.v494659 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (P.v494659 0) (fun a b ha hb => by simpa using w058150 hC ha hb)
    (w520859 hC P) h

theorem w479887 {P : w877358 k F} {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.v494659 n (f i)) : P.v494659 n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (P.v494659 n) (fun a b ha hb => hC.w252861 k F P n a b ha hb) (Or.inl rfl) h

theorem v994837 {P : w877358 k F} {a : F} {c : k} (h : P.v494659 1 (a - algebraMap k F c)) :
    P.val a = c := by
  have hex : ∃ c : k, P.v494659 1 (a - algebraMap k F c) := ⟨c, h⟩
  have w573381 : P.val a = Classical.choose hex := by
    simp [w877358.val, hex]
  have hs := Classical.choose_spec hex
  rw [w573381]
  by_contra w713276
  have h2 : P.v494659 1 (algebraMap k F (c - Classical.choose hex)) := by
    have := w305260 hC hs h
    convert this using 1
    simp [map_sub]
  rcases h2 with h2 | h2
  · apply w713276
    have := (algebraMap k F).injective (h2.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · rw [hC.w041664 k F P _ (sub_ne_zero.mpr (Ne.symm w713276))] at h2
    omega

theorem v767216 {P : w877358 k F} {a : F} (h : P.v494659 1 a) : P.val a = 0 :=
  v994837 hC (by simpa using h)

end Ord


section w738162

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (hC : w325526)
  (hV : Val.v602443) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : v782116 X b)
include hC

omit [w030724 k K] in
theorem w661348 [w030724 k K] {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : w877358 k K) :
    y.v494659 (-((w : ℤ) * X.K y)) φ := by
  have := (hC.w335429 k K ((w : ℤ) • X.K + 0) φ).mp hφ y
  simpa using this

include hV hb

theorem w178053 (w : ℕ) (y : w877358 k K) (hy : y.v494659 0 X.x) :
    y.v494659 ((w : ℤ) * X.K y) (v809484 X b ^ w) := by
  obtain ⟨-, -, -, -, w472461⟩ := hV.w308158 k K X s b hb
  have h1 : y.v494659 1 (X.x - algebraMap k K (y.val X.x)) := hC.w701526 k K y _ hy
  obtain ⟨-, -, hK, w594884, w222182⟩ := (w472461 y).2 _ h1
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i0, w802658⟩ := hc
    have w450383 : v809484 X b = (X.x - algebraMap k K (b i0)) *
        ∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i)) :=
      (Finset.mul_prod_erase Finset.univ (fun i => X.x - algebraMap k K (b i))
        (Finset.mem_univ i0)).symm
    have hf : y.v494659 (X.K y + 1) (X.x - algebraMap k K (b i0)) := by
      right; rw [w802658, hK]; omega
    have hr : y.v494659 0 (∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i))) := by
      apply w235817 hC
      intro i hi
      right
      rw [w222182 (b i) (fun h => (Finset.mem_erase.mp hi).1 (hb.inj (h.trans w802658.symm)))]
    have hd : y.v494659 (X.K y + 1) (v809484 X b) := by
      rw [w450383]; simpa using w058150 hC hf hr
    have hw : (0 : ℤ) ≤ (w : ℤ) := by positivity
    refine w826404 (w830022 hC hd w) ?_
    nlinarith
  · have hd : y.v494659 0 (v809484 X b) := by
      apply w235817 hC
      intro i _
      right
      rw [w222182 (b i) (fun h => hc ⟨i, h⟩)]
    rw [w594884 hc]
    simpa using w830022 hC hd w

theorem v675756 (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : w877358 k K) (hy : y.v494659 0 X.x) :
    y.v494659 0 (φ * v809484 X b ^ w) := by
  simpa using w058150 hC (w661348 hC X hφ y) (w178053 hC hV X b hb w y hy)

theorem w857930 (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : w877358 k K) {c : k}
    (hy : y.v494659 1 (X.x - algebraMap k K c)) (hc : c ∉ Set.range b) : y.v494659 0 φ := by
  obtain ⟨-, -, -, -, w472461⟩ := hV.w308158 k K X s b hb
  obtain ⟨-, -, -, w594884, -⟩ := (w472461 y).2 c hy
  simpa [w594884 hc] using w661348 hC X hφ y

end w738162

section w712523

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (hC : w325526)
  (hV : Val.v602443) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : v782116 X b)
include hC hV hb

theorem w018069 (N₀ N w : ℕ) (hN₀ : v957260 X + s ≤ N₀) (hN : w * N₀ ^ 2 + N₀ ≤ N) {φ : K}
    (hφ : φ ∈ X.R w 0)
    (h0 : ∀ Q : w877358 k K, w405182 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0) :
    φ = 0 := by
  obtain ⟨w592256, hfd, -, -, w472461⟩ := hV.w308158 k K X s b hb
  have := hfd
  have : CharZero k := (‹w030724 k K›).w734117
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  set ψ := φ * v809484 X b ^ w with hψ
  have w344415 := hb.two
  set i0 : Fin s := ⟨0, by omega⟩
  set w674330 : Fin s := ⟨1, by omega⟩
  have hd : b w674330 - b i0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hb.inj h
    simp [i0, w674330, Fin.ext_iff] at this)
  set cc : ℕ → k := fun l => b i0 + (l : k) * (b w674330 - b i0) with hcc
  have hinj : Function.Injective cc := by
    intro l l' h
    simp only [hcc, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have w627932 : ∀ i, 1 ≤ i → i ≤ v957260 X → v159054 X (ψ ^ i) = 0 := by
    intro i hi1 w264240
    obtain ⟨-, w813819⟩ := hV.w110439 k K X s b hb w φ hφ i
    set L := (Finset.range (N + 1)).filter (fun l => cc l ∉ Set.range b) with hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun l : L => cc l.1) (fun l l' h => Subtype.ext (hinj h))
    · rintro ⟨l, hl⟩
      have hl' := Finset.mem_filter.mp hl
      have hreg : ∀ y : w877358 k K, y.v494659 0 X.x → y.v494659 0 (ψ ^ i) := fun y hy => by
        simpa using w830022 hC (v675756 hC hV X b hb w hφ y hy) i
      rw [hV.w801561 k K X s b hb (ψ ^ i) hreg (cc l) hl'.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro y
      rw [finsum_eq_if]
      split_ifs with hy
      swap
      · rfl
      obtain ⟨hy0, hyv, -, -, -⟩ := (w472461 y).2 _ hy
      have w494155 : w405182 X b N y :=
        ⟨hy0, i0, w674330, l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'.1), hyv⟩
      have w961853 := h0 y w494155 (by rw [hyv]; exact hl'.2)
      have hφ1 : y.v494659 1 φ := by
        have := hC.w701526 k K y φ (w857930 hC hV X b hb w hφ y hy hl'.2)
        simpa [w961853] using this
      have w450383 := w178053 hC hV X b hb w y hy0
      obtain ⟨-, -, -, w594884, -⟩ := (w472461 y).2 _ hy
      rw [w594884 hl'.2, mul_zero] at w450383
      have w368949 : y.v494659 1 ψ := by simpa using w058150 hC hφ1 w450383
      apply v767216 hC
      refine w826404 (w830022 hC w368949 i) ?_
      omega
    · rw [Fintype.card_coe]
      have w373821 : ((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).card ≤ s := by
        calc _ = (((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).image cc).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.image b).card := by
              apply Finset.card_le_card
              intro c hc
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨j, hj⟩ := not_not.mp (Finset.mem_filter.mp hl).2
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          _ ≤ s := by simpa using Finset.card_image_le (s := Finset.univ) (f := b)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.range (N + 1)) (fun l => cc l ∉ Set.range b)
      rw [Finset.card_range] at hsplit
      have hA : (s - 2) * w * i ≤ w * N₀ ^ 2 := by
        calc (s - 2) * w * i ≤ N₀ * w * N₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = w * N₀ ^ 2 := by ring
      have := w813819
      rw [hL, hψ]
      generalize (s - 2) * w * i = A at *
      generalize w * N₀ ^ 2 = B at *
      omega
  have w046262 : ∀ i, 1 ≤ i → i ≤ finrank k⟮X.x⟯ K → Algebra.trace k⟮X.x⟯ K (ψ ^ i) = 0 := by
    intro i h1 h2
    obtain ⟨hIs, -⟩ := hV.w110439 k K X s b hb w φ hφ i
    have w545690 : aeval (AdjoinSimple.gen k X.x) (v159054 X (ψ ^ i)) =
        Algebra.trace k⟮X.x⟯ K (ψ ^ i) := hIs
    rw [← w545690, w627932 i h1 h2, map_zero]
  obtain ⟨e, he0, hrec, hsum⟩ := hV.w053241 k⟮X.x⟯ K ψ
  have he : ∀ j, 1 ≤ j → j ≤ finrank k⟮X.x⟯ K → e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hr := hrec j
      have hs0 : ∑ i ∈ Finset.range j, e i * Algebra.trace k⟮X.x⟯ K (ψ ^ (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [w046262 (j - i) (by omega) (by omega), mul_zero]
      rw [hs0, neg_zero] at hr
      rcases mul_eq_zero.mp hr with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
      · exact h
  rw [Finset.sum_range_succ'] at hsum
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [he (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_smul])] at hsum
  rw [zero_add, he0, one_smul, Nat.sub_zero] at hsum
  have w774950 : ψ = 0 := eq_zero_of_pow_eq_zero hsum
  rw [hψ] at w774950
  rcases mul_eq_zero.mp w774950 with h | h
  · exact h
  · exfalso
    have h' := eq_zero_of_pow_eq_zero h
    simp only [v809484] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    apply w592256
    rw [sub_eq_zero.mp hi]
    exact isAlgebraic_algebraMap _

end w712523

end w592434

theorem w592434 : w290679 := by
  intro hC hV N₀ N w K _ _ _ X s b hb hN₀ hN hw
  obtain ⟨-, -, -, hfin, w472461⟩ := hV.w308158 w687479 K X s b hb
  refine ⟨?_, ?_⟩
  · have hsub : {Q | w405182 X b N Q} ⊆ ⋃ (i : Fin s) (j : Fin s) (l : Fin (N + 1)),
        {y : w877358 w687479 K |
          y.v494659 1 (X.x - algebraMap w687479 K (b i + ((l : ℕ) : w687479) * (b j - b i)))} := by
      rintro Q ⟨w307765, i, j, l, hl, w573381⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i, j, ⟨l, by omega⟩, ?_⟩
      have := hC.w701526 w687479 K Q X.x w307765
      rw [w573381] at this
      exact this
    exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun l => hfin _).subset hsub
  · intro r f hli hf
    let G := {Q : w877358 w687479 K | w405182 X b N Q ∧ Q.val X.x ∉ Set.range b}
    let v : G → (Fin r → w687479) := fun Q i => Q.1.val (f i)
    have w477261 : Submodule.span w687479 (Set.range v) = ⊤ := by
      by_contra w713276
      obtain ⟨ℓ, hℓ, w428092⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr w713276) inferInstance
      let c : Fin r → w687479 := fun i => ℓ fun j => if i = j then 1 else 0
      have w534591 : ∀ u, ℓ u = ∑ i, u i * c i := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ ℓ u]; rfl
      have hc : c ≠ 0 := by
        intro hc0
        apply hℓ
        refine LinearMap.ext fun u => ?_
        rw [w534591 u]
        simp [hc0]
      have w579418 : ∀ Q : G, ∑ i, Q.1.val (f i) * c i = 0 := by
        intro Q
        have hmem : ℓ (v Q) ∈ (Submodule.span w687479 (Set.range v)).map ℓ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨Q, rfl⟩)
        rw [w428092, Submodule.mem_bot, w534591] at hmem
        exact hmem
      set φ : K := ∑ i, c i • f i with w121837
      have hφ : φ ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
      have w107972 : ∀ Q : w877358 w687479 K, w405182 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0 := by
        intro Q hQ hQb
        have h1 : Q.v494659 1 (X.x - algebraMap w687479 K (Q.val X.x)) := hC.w701526 w687479 K Q X.x hQ.1
        have hsum : Q.v494659 1 (φ - algebraMap w687479 K (∑ i, c i * Q.val (f i))) := by
          have heq : φ - algebraMap w687479 K (∑ i, c i * Q.val (f i)) =
              ∑ i, algebraMap w687479 K (c i) * (f i - algebraMap w687479 K (Q.val (f i))) := by
            simp [w121837, Algebra.smul_def, map_sum, mul_sub, Finset.sum_sub_distrib]
          rw [heq]
          apply w592434.w479887 hC
          intro i _
          have := w592434.w058150 hC (w592434.w133803 hC Q (c i))
            (hC.w701526 w687479 K Q (f i) (w592434.w857930 hC hV X b hb w (hf i) Q h1 hQb))
          simpa using this
        rw [w592434.v994837 hC hsum]
        have := w579418 ⟨Q, hQ, hQb⟩
        simpa [mul_comm] using this
      have w018247 := w592434.w018069 hC hV X b hb N₀ N w hN₀ hN hφ w107972
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c w018247))
    obtain ⟨B, w541748, w148938, w711618⟩ := exists_linearIndependent w687479 (Set.range v)
    let β := Basis.mk w711618 (by rw [Subtype.range_coe, w148938, w477261])
    let e : B ≃ Fin r := β.indexEquiv (Pi.basisFun w687479 (Fin r))
    have hQ : ∀ j : Fin r, ∃ Q : G, v Q = (e.symm j).1 := fun j => w541748 (e.symm j).2
    choose Q w715335 using hQ
    refine ⟨fun j => (Q j).1, fun j => (Q j).2, ?_⟩
    have hcols : LinearIndependent w687479 (Matrix.of fun i j => (Q j).1.val (f i)).col := by
      have : (Matrix.of fun i j => (Q j).1.val (f i)).col =
          fun j => ((e.symm j) : Fin r → w687479) := by
        funext j i
        rw [← w715335 j]
        rfl
      rw [this]
      exact w711618.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end w439130.w893729.w303889
