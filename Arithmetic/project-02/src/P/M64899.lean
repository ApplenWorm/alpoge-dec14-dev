import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical

namespace w982565

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w248310 {V : Type} [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) (W : Submodule Ω V)
    (h : ∀ v ∈ W, ν' v = ν v) : drop ν ν' W = 0 := by
  have hb : ∀ j, v929462 W j ∈ W := fun j => by
    unfold v929462
    split_ifs
    · exact (Module.finBasis Ω W j).2
    · exact W.zero_mem
  have w573381 : w907786 Ω ν (v929462 W) = w907786 Ω ν' (v929462 W) := by
    unfold w907786
    congr 1
    funext g
    refine Finset.prod_congr rfl fun i _ => (h _ ?_).symm
    exact W.sum_mem fun j _ => W.smul_mem _ (hb j)
  rw [drop, w573381, sub_self]

theorem w284990 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {ρ r : ℕ} (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω)
    (w477261 : Submodule.span Ω (Set.range η) = X.R 2 0) (w041700 : w430315 b (w460837 X 2 b) η)
    (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) {q : F} (hq : q ∈ X.R 2 0) (w094685 : w460837 X 2 b q ≤ 1) (a : Fin r) :
    b (ξ a q) ≤ 1 := by
  rw [← w477261, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  rw [w041700 c] at w094685
  rw [map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' ((Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ j)).trans w094685) (hξ a j)

omit [Algebra L Ω] in
theorem w899556 {S : w753444 L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : w289150 Ω F S) {ρ r : ℕ}
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (w477261 : Submodule.span Ω (Set.range η) = X.R 2 0)
    (w041700 : w430315 b (w460837 X 2 b) η) (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) : w353121 X b M ∅ ξ = 0 := by
  have hmem : ∀ j, η j ∈ w717762 X b M ∅ := fun j => by
    refine ⟨w477261 ▸ Submodule.subset_span ⟨j, rfl⟩, ?_, by simp⟩
    have := w041700 (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [this]
    refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp
  have hle : ∀ v ∈ X.R 2 0, ∀ a, b (ξ a v) ≤ v386819 b (w717762 X b M ∅) v := by
    intro v w573381 a
    have w713276 : {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ w717762 X b M ∅) ∧
        (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}.Nonempty := by
      have hv' := w573381
      rw [← w477261, Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, hc⟩ := hv'
      exact ⟨Finset.univ.sup fun i => b (c i), ρ, c, η, hmem,
        fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), hc.symm⟩
    refine le_csInf w713276 ?_
    rintro s ⟨n, c, q, hq, hc, rfl⟩
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul' (hc i) (w284990 X b η ξ w477261 w041700 hξ (hq i).1 (hq i).2.1 a)
  unfold w353121
  rw [w248310 _ _ _ fun v w573381 => ?_]
  · simp
  · simp only [Pi.sup_apply]
    exact sup_eq_left.2 (Finset.sup_le fun a _ => hle v w573381 a)


theorem w362265 (k : w032377) [w030724 Ω F] {t : Ω} (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F) (X : Frame Ω F)
    (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b.1 M) (hn : S.v259673 = ∅) : S.w252693 := by
  have w339905 : ∀ β, S.w224517 β = β := fun β => by
    by_contra h
    have : β ∈ S.v259673 := by
      unfold w753444.v259673
      exact (Set.Finite.mem_toFinset _).2 h
    simp [hn] at this
  have hconn := k.conn L Ω F t ht hg X b S M hM
  have w795580 := k.model.degree L Ω F t ht X b S M hM.pre
  have w313712 : ∀ i j : S.ι, i = j := fun i j => by
    have := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [w339905]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := this ▸ Set.mem_univ j
    exact (Set.mem_singleton_iff.1 hj).symm
  refine ⟨fun i => ?_, fun β hβ => by simp [hn] at hβ⟩
  have hsum : ∑ j, S.d j = S.d i := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (w313712 j i) hj]
  have : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
  refine ⟨by omega, fun h => by omega⟩


theorem v855644 (hC : w325526) [w030724 Ω F] (P : w877358 Ω F) {a : F} (ha : P.v494659 0 a) (n : ℕ) :
    P.v494659 0 (a ^ n) ∧ P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using P.w133803 hC.w041664 (1 : Ω), ?_⟩
    simpa using P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (1 : Ω)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨by simpa using P.w058150 hC.w633397 ih.1 ha, ?_⟩
    rw [P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ih.1 ha, ih.2]

theorem w692485 (hC : w325526) [w030724 Ω F] (P : w877358 Ω F) {a : F} (ha : P.v494659 0 a) :
    P.val (-a) = -P.val a := by
  apply P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
  have h := P.w621548 hC.w633397 (P.w086193 hC.w701526 ha)
  rw [map_neg]
  convert h using 1
  ring


theorem w474827 (k : w032377) [w030724 Ω F] {t : Ω} (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F) (X : Frame Ω F)
    (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b.1 M) (hB : S.w252693) (x : w877358 Ω F) :
    ∃ s ∈ X.R 3 0, w460837 X 3 b.1 s ≤ 1 ∧ x.v494659 0 (s * M.gen X (M.sp x) ^ 3) ∧
      b.1 (x.val (s * M.gen X (M.sp x) ^ 3)) = 1 := by
  have hC := k.w482450
  obtain ⟨s, hs, hsn, h1⟩ := k.w495968 L Ω F t ht hg X b S M hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  simp only [Height.v851782, v581810.v325187] at h1
  have w922698 : x.v121985 x.v901826 = 1 := x.w768506 hC.w477299
  obtain ⟨hD, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 x w922698
  have w333139 : x.v121985 (M.gen X (M.sp x)) = X.K x := (k.form.w382262 L Ω F t ht hg X b S M hM).2.1 _ x (Or.inl rfl)
  have hsx : x.v494659 (-(3 * X.K x)) s := by simpa using (hC.w335429 Ω F _ s).1 hs x
  have w029106 : x.v494659 0 (s / X.D x.v901826 ^ (3 : ℤ)) := by
    by_cases hs0 : s = 0
    · left; simp [hs0]
    right
    rw [x.w620740 hC.w633397 hs0 (zpow_ne_zero _ hD), x.w674486 hC.w633397 hD]
    have := hsx.resolve_left hs0
    omega
  have w767044 : x.v494659 0 (M.gen X (M.sp x) * X.D x.v901826) := by
    by_cases hg0 : M.gen X (M.sp x) = 0
    · left; simp [hg0]
    right
    rw [hC.w633397 Ω F x _ _ hg0 hD, w333139]
    omega
  have w472461 : x.v121985 (s / X.D x.v901826 ^ (3 : ℤ)) = 0 := by
    by_cases hf' : s / X.D x.v901826 ^ (3 : ℤ) = 0
    · rw [hf', w877358.v511322]
    have hle : 0 ≤ x.v121985 (s / X.D x.v901826 ^ (3 : ℤ)) := w029106.resolve_left hf'
    by_contra w713276
    have hpos : 0 < x.v121985 (s / X.D x.v901826 ^ (3 : ℤ)) := lt_of_le_of_ne hle (Ne.symm w713276)
    simp only [w877358.v010477, hpos, ↓reduceIte, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  simp only [w877358.v010477, w472461] at h1
  simp only [sub_zero, Int.toNat_zero, w877358.v706487, w472461, neg_zero, zpow_zero, mul_one] at h1
  have heq : s * M.gen X (M.sp x) ^ 3 =
      s / X.D x.v901826 ^ (3 : ℤ) * (M.gen X (M.sp x) * X.D x.v901826) ^ 3 := by
    field_simp
  have hp := v855644 hC x w767044 3
  rw [heq]
  refine ⟨by simpa using x.w058150 hC.w633397 w029106 hp.1, ?_⟩
  rw [x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 w029106 hp.1, hp.2, map_mul, map_pow]
  exact h1


theorem w446711 (k : w032377) [w030724 Ω F] {t : Ω} (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F) (X : Frame Ω F)
    (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b.1 M) (hB : S.w252693) (β : S.w931005) :
    ∃ s ∈ X.R 3 0, w460837 X 3 b.1 s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0 := by
  have hC := k.w482450
  obtain ⟨-, w392273, w896231, w588374, -⟩ := k.form.w382262 L Ω F t ht hg X b S M hM
  obtain ⟨x, hx⟩ := hM.w571671 β
  obtain ⟨s, hs, hsn, hx0, h1⟩ := w474827 k ht hg X b hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  have w997474 : s * M.gen X β ^ 3 = s * M.gen X (M.sp x) ^ 3 ∨
      s * M.gen X β ^ 3 = -(s * M.gen X (M.sp x) ^ 3) := by
    rcases hx with hx | hx
    · left; rw [hx]
    · by_cases ho : S.w224517 β = β
      · left; rw [hx, ho]
      · right
        have hn : β ∈ S.v259673 := by
          unfold w753444.v259673
          exact (Set.Finite.mem_toFinset _).2 ho
        rw [hx, (k.model.w140320 L Ω F t ht X b S M hM.pre β hn).1]
        ring
  have hsx : ∀ P : w877358 Ω F, P.v494659 (-(3 * X.K P)) s := fun P => by
    simpa using (hC.w335429 Ω F _ s).1 hs P
  have w573381 : ∀ i, M.w393737 X (-1) i (M.gen X β) = 1 → M.v i (s * M.gen X β ^ 3) ≤ 1 := fun i hi => by
    have hD := ((k.model.vertex L Ω F t ht X b S M hM.pre) i).2.2
    have he : s * M.gen X β ^ 3 =
        s / X.D (M.z i) ^ (3 : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ 3 := by
      rw [zpow_neg_one]
      field_simp
    unfold w289150.w393737 at hi
    rw [he, map_mul, map_pow, hi, one_pow, mul_one]
    calc M.v i (s / X.D (M.z i) ^ (3 : ℤ)) = M.w393737 X 3 i s := rfl
      _ ≤ w460837 X 3 b.1 s := by
        rw [w588374 3 (by norm_num) s hs]
        exact Finset.le_sup (f := fun i => M.w393737 X 3 i s) (Finset.mem_univ i)
      _ ≤ 1 := hsn
  have hO : s * M.gen X β ^ 3 ∈ M.v129527 β := by
    refine ⟨fun x' hx' => ?_, w573381 _ (w896231 β).1, w573381 _ (w896231 β).2.1⟩
    by_cases hg0 : M.gen X β = 0
    · left; simp [hg0]
    have h3 : x'.v494659 (3 * X.K x') (M.gen X β ^ 3) :=
      Or.inr (by rw [x'.v182947 hC.w633397 hg0, w392273 β x' hx']; push_cast; rfl)
    simpa using x'.w058150 hC.w633397 (hsx x') h3
  have w313712 : b.1 (x.val (s * M.gen X β ^ 3)) = 1 := by
    rcases w997474 with e | e
    · rw [e]; exact h1
    · rw [e, w692485 hC x hx0, Valuation.map_neg]; exact h1
  intro h0
  have hlt := (hM.value β _ hO).2 x hx
  rw [h0, map_zero, sub_zero, w313712] at hlt
  exact lt_irrefl _ hlt


end w982565

open w982565 in
theorem w214834 : w758971 := by
  intro k _ L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  have w544947 := k.w453110 ht
  have w844735 : ∀ (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S}, w887255 E.X b.1 M → S.w252693 →
      w740853 E.X b.1 M ∅ :=
    fun b S M hM hB => ⟨hM, Finset.empty_subset _, w446711 k ht hg E.X b hM hB, by simp⟩
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨S, M, hM, hB, -⟩ := k.w050415 L Ω F t ht hg C b
    rw [hCX] at hM
    exact ⟨S, M, w844735 b hM hB⟩
  · have h1 := (k.nodal L Ω F t ht hg C).2.1
    have h2 := k.w517536 L Ω F t ht hg C 2 (by norm_num) ρ η hE.ind fun i => by
      rw [hCX, ← hE.span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h3 := w441816 w544947 (Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
    refine w633383 (w544947.both _ _ h1 (w544947.both _ _ h2 h3)) fun b ⟨hG, w041700, hI⟩ => ?_
    obtain ⟨S, M, hM, hn, -⟩ := hG
    rw [hCX] at hM
    refine ⟨S, M, w844735 b hM (w362265 k ht hg E.X b hM hn), hn, ?_⟩
    have w271409 : w430315 b.1 (w460837 E.X 2 b.1) η := by
      simpa [v861911.ν, hCX] using w041700
    rw [w899556 E.X b.1 M η ξ hE.span w271409 fun a j => ?_]
    rw [← hE.w382262]
    exact (hI _ (Finset.mem_image.2 ⟨(a, j), Finset.mem_univ _, rfl⟩)).1

end w439130.w893729.v024315
