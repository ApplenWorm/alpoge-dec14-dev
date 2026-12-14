import P.M33028

set_option autoImplicit false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
variable {D : w063846} (C : D.v410370) {ζ : ℂ}

theorem w803665 (r : w810138.w527224.w243048) (m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : v167553 C m), v827334 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, w418758 f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, H⟩ := r m
  refine ⟨(C.r 3 + 1) * c, fun σ _ L _ _ _ S X Z T ξ ev N I h w838305 w512847 => ?_⟩
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self w838305).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ w512847⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 w501625
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, w418758 f D B → w418758 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).v121055 (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := w418758.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (w810138.w527224.I.w791833 Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).v121055 (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).v121055 (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (w810138.w527224.I.w791833 Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)

theorem v537254 (w611673 : w092639) (hST : w907405) (w199738 : w810138.w527224.w642110) (w069827 : w810138.w527224.w026662) (w219397 : w810138.w527224.w895880) (w391106 : w160960) (hH : w844289) (w833823 : w249175)
    (z : w182391 C ζ) (m₀ m c₁ n : ℕ) (w596958 : w988602 C) (w942729 : w790695 C ζ m₀) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : v167553 C m) x (k : w870640) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : w377109 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, w704127 I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    w261936 D U (x false) → D.v547096 U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, w418758 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    w806987 I ζ m₀ c₁ P x y v 𝒬 w → v721114 D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, w833823⟩ := w833823 D C ζ z m n w596958
  obtain ⟨w915672, hH⟩ := hH D C ζ z m n w596958
  obtain ⟨w383179, w611673⟩ := w611673 n
  obtain ⟨w550517, w942729⟩ := w942729
  obtain ⟨w548892, h7⟩ := (((w810138.w527224.w456837.w497977.v011996.add (w810138.w527224.w456837.w497977.v011996.pow w550517)).pow c₁).add (w810138.w527224.w456837.w497977.v011996.pow w550517)).add
    ((w810138.w527224.w456837.w497977.const m).add ((w810138.w527224.w456837.w497977.const 2).mul ((w810138.w527224.w456837.w497977.const m₀).mul (w810138.w527224.w456837.w497977.v011996.pow w550517))))
  obtain ⟨c, hc⟩ := w145815 n c2 (w915672 + 1) 3 w383179 w548892
  refine ⟨c, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd w512847 hz w437290 hpr hk hN₀ w390683 rel hQ => ?_⟩
  have w468464 := hd.two
  have w009678 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X w468464 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases w833823 L I x _ X Z T ξ ev N U N₀ v (w413455 n c2 X) hd (w009678.trans w512847) w437290 hpr hN₀ with h | ⟨J, w219439, w513829, w485398, w217272, w285842, hl⟩
  · exact .inl (w259692 h (by exact_mod_cast w009678))
  right
  have w505485 : X ≤ w387513 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, w545725, w369714, w900349, ⟨Λ⟩⟩ := w942729 (w387513 n c2 X) w219439 (w468464.trans w505485) w217272
    (w285842.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (w468464.trans w505485)
  replace hc := fun N => hc X w468464 _ N le_rfl
  beta_reduce at h7
  generalize w387513 n c2 X ^ w550517 = Y at w369714 Λ h7
  generalize w387513 n c2 X ^ w548892 = b at h7 hc
  obtain ⟨G, w521630, O, hd', ok, hto, sep, w628036, hex, hB⟩ := hl m₀ l Y Λ lp w900349 (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ w387513 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z w521630 N m₀ l Y Λ G hd'.mod w468464 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have w314287 : 0 < Module.finrank (v436134 T) (G.K T ξ) := Module.finrank_pos
  have w492572 : 0 < (X + b) ^ (w915672 + 1) := pow_pos (by omega) _
  have w352017 : X + b ≤ (X + b) ^ (w915672 + 1) := Nat.le_self_pow (by omega) _
  have w926680 : (X + Y) ^ w915672 ≤ (X + b) ^ (w915672 + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (v436134 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have w582664 := IntermediateField.subset_adjoin (v436134 T) (E := L)
  obtain ⟨ψ, w155750, hψ, w240374⟩ := w611673 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (w915672 + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (w582664 _ ⟨.inl i, rfl⟩), (un _ Y _).1 (w582664 _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (w582664 _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (w582664 _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (w582664 _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (w582664 _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono w926680 (pow_le_pow_right₀ one_le_two w926680)) w513829 w485398 sep w628036 sat (w514484 w314287 w492572 hBc)
  clear hc w352017 w926680
  have w795580 : v957260 T (ψ : L) ≤ Module.finrank (v436134 T) (G.K T ξ) := w242273 _ ψ
  generalize Module.finrank (v436134 T) (G.K T ξ) = N₁ at hF w314287 hψ w240374 w795580
  generalize (X + b) ^ (w915672 + 1) = W at hF w492572 hψ w240374
  have w121947 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have w717726 : N₁ * W * w971688 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold w971688; ring
  rw [w121947] at hψ
  change w357067 T (ψ : L) _ (2 ^ w864189 n w383179 X W N₁) at hψ
  rw [w717726] at w240374
  unfold w461042 at hF
  have w109557 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ w240374 w109557
  generalize w864189 n w383179 X W N₁ = E at hF hψ
  have x0 : val w521630 (ψ : L) ≠ 0 := fun e => w155750 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ w521630 ψ D E N₁ Z hd'.mod.indep hψ w795580 (by omega) (by omega) e))
  have w971503 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w069827 m _ L _ X Z T ξ w521630 N ψ D _ hd'.mod w971503 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have main := w219397 k (Fin m) y (y I.z) (val w521630 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, w069785⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, w961203, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp w961203
      have w753680 := w867645 O' (by simpa using (w559312 _ O' _).1 wp) pp fun h : p ∣ N => w069785 (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := w948686 w391106 hd'.mod ok hto w753680 (fun f a => rel f (a.mono w390683 (pow_le_pow_right₀ one_le_two w390683))) _
        (hM p hp (fun h => w069785 (h.mul_left _)) O' e)
      refine w199738 m n L _ X Z T ξ w521630 N I.z Q F O O' ψ _ hd'.mod hT (le (w582664 _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 w628036 w753680 w961203
        fun σ h1 h2 => w240374 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [w059768] using (w475558 w628036 σ (MvPolynomial.X i)).1)
  have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w463900 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) w079641
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := w997000 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) w109557)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := w959417 (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have w624511 := w816603 (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have w886459 : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith

theorem w770283 : w875239 := by
  intro h2 w611673 hST w443249 w199738 w069827 w219397 w391106 hH w833823 D K ζ z m₀ m c₁ w596958 w942729
  choose cn w621878 using fun n => v537254 K w611673 hST w199738 w069827 w219397 w391106 hH w833823 z m₀ m c₁ n w596958 w942729
  obtain ⟨c1, hR⟩ := w803665 K w443249 m
  obtain ⟨C, w821773, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I x k _ y U N P v 𝒬 w hat his hz w437290 hpr w260135 hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) w260135 with ⟨G, Q, w400965, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, w390683, w763171, mod, w157548⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have w979360 : 0 < G.natAbs := Int.natAbs_pos.2 w400965
    have s1 := w959417 𝒬 w979360 fun p hp => by
      obtain ⟨pp, wp, w961203, wz⟩ := hQ.1 p hp
      generalize w p = w at wp w961203 wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := w867645 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (w713358 w w961203 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := w816603 (a := P ^ C') w979360 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have w624511 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have w468464 : 2 ≤ X := w260135.trans w390683
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left w763171 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod w468464 (up _ w821773)
  rcases w621878 n L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨w468464, mod, w157548, hat, r2 (w761815 (algebraMap k ℂ) his w390683)⟩
    (up _ (hC n nm)) hz w437290 hpr (hk.trans w390683) (hN.trans (Nat.pow_le_pow_right two_pos w390683)) w390683 r1 hQ with h | h
  · exact .inl (w259692 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 w390683)) top))

end w581521.H.U
