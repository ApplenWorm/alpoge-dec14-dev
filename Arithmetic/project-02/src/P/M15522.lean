import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w762172

section Laws

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
theorem v511322 (P : w877358 k F) : P.v121985 0 = 0 := by
  have h : P.w600707 0 = 0 := by
    unfold w877358.w600707
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨B, hB⟩
    have : B + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hB this
    omega
  simp [w877358.v121985, P.R.zero_mem, h]

omit [w030724 k F] in
theorem w826404 {P : w877358 k F} {m n : ℤ} {a : F} (h : P.v494659 n a) (hmn : m ≤ n) : P.v494659 m a :=
  h.imp_right fun h => hmn.trans h

theorem w621548 (L : w325526) {P : w877358 k F} {n : ℤ} {a : F} (h : P.v494659 n a) : P.v494659 n (-a) := by
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have e : -a = algebraMap k F (-1) * a := by simp
  rw [e, L.w633397 k F P _ _ (by simp) ha, L.w041664 k F P (-1) (by norm_num)]
  simpa using h

theorem w305260 (L : w325526) {P : w877358 k F} {n : ℤ} {a b : F} (ha : P.v494659 n a) (hb : P.v494659 n b) :
    P.v494659 n (a - b) := by
  rw [sub_eq_add_neg]; exact L.w252861 k F P n a (-b) ha (w621548 L hb)

theorem w133803 (L : w325526) (P : w877358 k F) (c : k) : P.v494659 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.w041664 k F P c hc]

theorem v994837 (L : w325526) {P : w877358 k F} {a : F} {c : k}
    (h : P.v494659 1 (a - algebraMap k F c)) : P.val a = c := by
  have h0 : P.v494659 0 a := by
    have := L.w252861 k F P 0 _ _ (w826404 h (by norm_num)) (w133803 L P c)
    simpa using this
  have h2 := w305260 L h (L.w701526 k F P a h0)
  by_contra w713276
  have hd : P.val a - c ≠ 0 := sub_ne_zero.mpr w713276
  have e : (a - algebraMap k F c) - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by
    rw [map_sub]; ring
  rw [e] at h2
  rcases h2 with h2 | h2
  · exact hd ((algebraMap k F).injective (by simpa using h2))
  · rw [L.w041664 k F P _ hd] at h2; norm_num at h2

theorem w926864 (L : w325526) (P : w877358 k F) {a : F} (ha : a ≠ 0) : P.v121985 a⁻¹ = -P.v121985 a := by
  have h := L.w633397 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : P.v121985 (1 : F) = 0 := by simpa using L.w041664 k F P 1 one_ne_zero
  omega

theorem w287788 (L : w325526) (Φ : Frame k F) {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) :
    Φ.D t ≠ 0 := by
  obtain ⟨D', hD'⟩ := L.w348956 k F t ht
  intro h0
  have e := L.w302471 k F D' Φ.D t hD'
  rw [h0, zero_smul] at e
  have h := Φ.hD
  rw [e] at h
  simp at h

theorem w489862 (L : w325526) {P : w877358 k F} {t : F} (ht : P.v121985 t = 1) :
    ∀ c : k, t ≠ algebraMap k F c := by
  rintro c rfl
  by_cases hc : c = 0
  · subst hc; simp [v511322] at ht
  · rw [L.w041664 k F P c hc] at ht; norm_num at ht

theorem w496052 (L : w325526) (P : w877358 k F) {t : F} (ht : P.v121985 t = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.v010477 t i 1 = 0 := by
  have h := (L.w368870 k F P t 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) ht (Or.inl rfl)
    (by omega) ?_).2 i (by simp [Finset.mem_Ico]; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite (algebraMap k F), ite_mul, Finset.sum_ite_eq']
    omega

end Laws


section Key

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem v233583 (L : w325526) (Φ : Frame k F) (P : w877358 k F) (c : k) {e : ℤ} (he : 2 ≤ e)
    (hw : P.v121985 (Φ.x - algebraMap k F c) = e) : Φ.K P ≠ 0 := by
  have : CharZero k := (inferInstance : w030724 k F).w734117
  set w := Φ.x - algebraMap k F c with w381514
  have w188873 : Φ.D w = 1 := by simp [w381514, Φ.hD]
  have hw0 : w ≠ 0 := by intro h; rw [h] at w188873; simp at w188873
  obtain ⟨t, ht⟩ := L.w477299 k F P
  rw [L.w381394 k F Φ P t ht, neg_ne_zero]
  intro w378312
  have w307709 := w287788 L Φ (w489862 L ht)
  have c1 := (L.w604795 k F P t (Φ.D t) ht w307709).2
  rw [w378312] at c1
  have c2 := (L.w604795 k F P t w ht hw0).2
  rw [hw] at c2
  have hE := (L.w078483 k F P t (Φ.D.restrictScalars ℤ) 0 ht (by intro c; simp)).2 w (e - 1)
  simp only [Derivation.restrictScalars_apply] at hE
  rw [w188873, w378312, hw, w496052 L P ht (by omega), show e - 1 + 1 - e = 0 by ring, Finset.Icc_self,
    Finset.sum_singleton, show e - 1 - 0 + 1 = e by ring] at hE
  have w681963 : ((e : ℤ) : k) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  simp only [Derivation.zero_apply, zero_add] at hE
  exact mul_ne_zero (mul_ne_zero c1 w681963) c2 hE.symm

end Key

theorem v207764 (T : Finset w687479) : ∃ m : ℤ, (m : w687479) ∉ T := by
  have hinf : (Set.range (fun m : ℤ => (m : w687479))).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := hinf.exists_notMem_finset T
  exact ⟨m, ha⟩

theorem v708288 (β : w687479) : β ∈ ((minpoly ℚ β).aroots w687479).toFinset := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  exact ⟨(minpoly.monic hi).ne_zero, minpoly.aeval ℚ β⟩

theorem w960055 {β a : w687479} (hβ : β ≠ 0) (ha : a ∈ ((minpoly ℚ β).aroots w687479).toFinset) :
    a ≠ 0 := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha
  rintro rfl
  have h0 := minpoly.coeff_zero_ne_zero hi hβ
  apply h0
  have := Polynomial.coeff_zero_eq_aeval_zero' (A := w687479) (minpoly ℚ β)
  rw [ha.2] at this
  exact (algebraMap ℚ w687479).injective (by simpa using this)

theorem w367578 {β a : w687479} (F : Type) [Field F] [Algebra F w687479] (γ : w687479 ≃ₐ[F] w687479)
    (ha : a ∈ ((minpoly ℚ β).aroots w687479).toFinset) :
    γ a ∈ ((minpoly ℚ β).aroots w687479).toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := Polynomial.aeval_algHom_apply (γ.toRingEquiv.toRingHom.toRatAlgHom) a (minpoly ℚ β)
  rw [ha.2, map_zero] at this
  simpa using this

end w762172

theorem w762172 : w505547 := by
  intro L _ F K _ _ _ _ _ _ n C
  obtain ⟨z, w100591, hzρ⟩ : ∃ z : K, (∀ c : w687479, z ≠ algebraMap w687479 K c) ∧ ∀ γ, C.ρ γ z = z := by
    by_contra hcon
    have w264725 : ∀ i, C.z i ∈ (⊥ : IntermediateField w687479 K) := by
      intro i
      by_contra hi
      exact hcon ⟨C.z i, fun c hc => hi (hc ▸ IntermediateField.algebraMap_mem _ c),
        fun γ => C.fix γ i⟩
    have htop : (⊤ : IntermediateField w687479 K) ≤ ⊥ := by
      rw [← C.w284285.1]
      exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact w264725 i)
    obtain ⟨x, hx, _⟩ := (inferInstance : w030724 w687479 K).w059386
    have hm : x ∈ (⊥ : IntermediateField w687479 K) := htop IntermediateField.mem_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    rw [← hc] at hx
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨w109557, hD0⟩ := L.w348956 w687479 K z w100591
  let w248082 : Frame w687479 K := ⟨z, w109557, hD0⟩
  obtain ⟨lam, w605702⟩ := w762172.v207764 (w248082.K.support.image fun P => P.val z)
  obtain ⟨w, w381514⟩ : ∃ w : K, w = z - algebraMap w687479 K (lam : w687479) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => w100591 lam (sub_eq_zero.mp (w381514 ▸ h))
  have w937357 : ∀ P : w877358 w687479 K, P.v494659 (-1) w⁻¹ := by
    intro P
    right
    rw [w762172.w926864 L P hw0]
    by_contra h
    have h2 : 2 ≤ P.v121985 w := by omega
    have hK := w762172.v233583 L w248082 P (lam : w687479) h2 (by rw [w381514])
    apply w605702
    refine Finset.mem_image.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hK, w762172.v994837 L (Or.inr ?_)⟩
    rw [← w381514]; omega
  have w293922 : ∀ c : w687479, w⁻¹ ≠ algebraMap w687479 K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (inv_eq_zero.mp (by simpa using hc))
    apply w100591 (c⁻¹ + lam)
    have e : w = algebraMap w687479 K c⁻¹ := by rw [map_inv₀, ← hc, inv_inv]
    rw [map_add, ← e, w381514]; ring
  obtain ⟨D1, hD1⟩ := L.w348956 w687479 K w⁻¹ w293922
  let w233421 : Frame w687479 K := ⟨w⁻¹, D1, hD1⟩
  let T := w233421.K.support.image fun P => P.val w⁻¹
  obtain ⟨mu, w952903⟩ := w762172.v207764 (T.image Neg.neg)
  let x : K := algebraMap w687479 K (mu : w687479) + w⁻¹
  have w252782 : D1 x = 1 := by simp [x, hD1]
  let X : Frame w687479 K := ⟨x, D1, w252782⟩
  let B := T.image fun t => (mu : w687479) + t
  let S : Finset w687479 := B.biUnion (fun β => ((minpoly ℚ β).aroots w687479).toFinset) ∪ {1, 2}
  have hS0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, w645343⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
      refine w762172.w960055 ?_ w645343
      intro h0
      exact w952903 (Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num
  have w530573 : ∀ γ : w687479 ≃ₐ[F] w687479, ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, w645343⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, hβ, w762172.w367578 F γ w645343⟩)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; exact map_one γ
      · right; exact map_ofNat γ 2
  have hS2 : 2 ≤ S.card := by
    have e : ({1, 2} : Finset w687479).card = 2 := Finset.card_pair (by norm_num)
    rw [← e]; exact Finset.card_le_card Finset.subset_union_right
  let b : Fin S.card → w687479 := fun i => (S.equivFin.symm i : w687479)
  have w880015 : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have w418262 : ∀ i, b i ∈ S := fun i => (S.equivFin.symm i).2
  have w773264 : ∀ a ∈ S, ∃ i, b i = a := fun a ha => ⟨S.equivFin ⟨a, ha⟩, by simp [b]⟩
  refine ⟨X, S.card, v957260 X + S.card, b,
    ⟨⟨w880015, hS2, ?_, ?_⟩, ⟨w880015, fun i => hS0 _ (w418262 i), ?_⟩, ?_, le_refl _⟩⟩
  · intro y hy w275887
    refine w773264 _ ?_
    have h1 : y.v494659 0 w⁻¹ := by
      have := w762172.w305260 L hy (w762172.w133803 L y (mu : w687479))
      simpa [X, x] using this
    have w573381 : y.val X.x = (mu : w687479) + y.val w⁻¹ := by
      apply w762172.v994837 L
      have := L.w701526 w687479 K y w⁻¹ h1
      convert this using 1
      simp only [X, x, map_add]; ring
    have hyT : y.val w⁻¹ ∈ T := Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr w275887, rfl⟩
    rw [w573381]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨_, hyT, rfl⟩, w762172.v708288 _⟩)
  · intro y
    exact L.w252861 w687479 K y (-1) _ _
      (w762172.w826404 (w762172.w133803 L y _) (by norm_num)) (w937357 y)
  · intro γ i
    obtain ⟨j, hj⟩ := w773264 _ (w530573 γ _ (w418262 i))
    exact ⟨j, hj.symm⟩
  · intro γ _
    show C.ρ γ x = x
    simp [x, w381514, map_add, map_sub, map_inv₀, hzρ]

end w439130.w893729.w303889
