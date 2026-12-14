module

public import P.M26907
public import P.M88766
public import P.M54645
public import P.M61968
public import P.M90682
public import P.M09991
public import P.M08321
public import P.M29883
public import P.M98810
public import P.M54756
public import P.M44204
public import P.M02432
public import P.M93586

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open w953319

open Classical in
theorem w467734 (hH : w883580.Field.v690086.w416668 L) (hR : w597149 L) (hC : w636409 (w761053 L)) :
    ∃ K₀ Q cH : ℕ, ∀ (β₀ A a : ℝ), 0 < β₀ → β₀ ≤ 1 / 10 → 12 ≤ A → 0 ≤ a → ∀ w402844 : ℕ,
    ∃ w908345 w066321 c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ w231743 : w177254 L β₀ A a c B, x₀ ≤ w231743.x → 1 ≤ w231743.I → Nonempty (w497097 w231743 K₀ Q cH w908345 w402844 w066321) := by
  obtain ⟨Q, hQp, w543909, w308868⟩ := w089773 L
  obtain ⟨w861420, w937059⟩ := w483298 L hH 20
  obtain ⟨w896681, w410505, w644256⟩ := w427040 hR
  obtain ⟨X₀, w640087⟩ := w430739 hC
  refine ⟨max Q (NumberField.discr L).natAbs, Q, max w861420 1, ?_⟩
  intro β₀ A a hβ₀ w183792 hA ha w402844
  have w110546 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  obtain ⟨c', w732008, w561876⟩ := w920300.v476373.w628808 hH (w402844 + 8) (by omega)
  have w112154 : 5 * ((w402844 + 2 : ℕ) : ℝ) * w896681 + 1 ≤ ((5 * (w402844 + 2) * ⌈w896681⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil w896681
    push_cast
    nlinarith
  obtain ⟨w281060, w462571⟩ := w092432 a ha (max w861420 1) (Fintype.card (L ≃ₐ[ℚ] L)) (w402844 + 2)
    (5 * (w402844 + 2) * ⌈w896681⌉₊ + 1) c' (w402844 + 8) w402844 w896681 w410505 (by omega) (by omega) rfl w732008 w112154
  refine ⟨w402844 + 2, 5 * (w402844 + 2) * ⌈w896681⌉₊ + 1, max w281060 (max w861420 1), fun c hc B => ?_⟩
  obtain ⟨w152623, hxp⟩ := w462571 c (le_of_max_le_left hc) B
  obtain ⟨w856154, hxs⟩ := w622029 a ha (max w861420 1) (Fintype.card (L ≃ₐ[ℚ] L)) (max Q (NumberField.discr L).natAbs)
    w110546 w896681 B
  obtain ⟨w043352, hxg⟩ := w659426 a ha
  obtain ⟨w474048, hxt⟩ := w119065 a ha
  refine ⟨max (max (max w152623 w856154) (max w043352 w474048)) (max X₀ 100), fun w231743 hx hI => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨w778419, hxs'⟩, w218006, w348813⟩, w435720, w117650⟩ := hx
  have hS := w231743.w370779
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have hcpos : 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have w857782 : (1 : ℝ) ≤ w231743.sc.T := by linarith [w231743.sc.w487912]
  have w420040 : (1 : ℝ) ≤ w231743.h := le_trans (one_le_pow₀ w857782) hS.w712866
  have w767044 : (0 : ℝ) < w231743.h := by linarith
  have w306346 : (1 : ℝ) ≤ w231743.h * w231743.sc.T := by nlinarith
  have w206306 : (1 : ℝ) ≤ w231743.sc.lo := le_trans (one_le_pow₀ w306346) hS.w406919
  have w726002 : w231743.sc.lo ≤ w231743.sc.Y := by
    obtain ⟨P, hP⟩ : w231743.sc.ω.S.Nonempty := by
      by_contra w713276
      rw [Finset.not_nonempty_iff_eq_empty] at w713276
      have := w231743.sc.ω.w654244
      rw [w713276, Finset.sum_empty] at this
      exact zero_ne_one this
    exact le_trans (w231743.sc.w694196 P hP).1 (w231743.sc.w694196 P hP).2
  have w221389 : (1 : ℝ) ≤ w552118 a (max w861420 1) := by
    unfold w552118
    have : (0 : ℝ) ≤ ((max w861420 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have w948457 : X₀ ≤ w231743.x ^ w552118 a (max w861420 1) := by
    refine le_trans w435720 ?_
    calc w231743.x = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ w231743.x ^ w552118 a (max w861420 1) := Real.rpow_le_rpow_of_exponent_le hx1 w221389
  obtain ⟨q₀, w244112, w200744, w211798, w391107⟩ := w640087 _ w948457
  obtain ⟨w776354, w610489, w859824, w208064, w246737, w079372, w879986, w432537, hxq, w998568, w124659, w491738, w328375, w985840⟩ :=
    hxs w231743.x hxs' w231743.sc.lo w231743.sc.Y w231743.w.w809109 w231743.q q₀ w206306 w726002 hS.w771002 hS.w490487 w231743.w455381 (Nat.cast_pos.2 (Nat.pos_of_ne_zero w231743.w107780.out)) w211798 w391107
  have w286731 : 10 * w896681 * max w231743.w.w809109 1 ≤ w808377 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ w231743.x a := by
    rwa [abs_of_pos (by linarith : (0 : ℝ) < w896681)] at w879986
  set Z := w808377 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ w231743.x a with w508491
  obtain ⟨w658687, w787238, w461882, w317558, w575868, w614421, w562039, w998374, hB1, w531667, w527030, w133359, w392292, w962453, hγ, hβ₁⟩ :=
    hxp w231743.x w231743.sc.T w231743.h w231743.sc.lo w231743.sc.Y w231743.sc.ω.Λ w231743.w.w809109 Z w778419 hS.w487912 hS.w712866 hS.w406919 hS.w659948 w726002
      hS.w771002 w859824 w776354 w286731
  have w081952 : (1 : ℝ) ≤ Z := by linarith
  have w650637 : Z ≤ Z ^ (w402844 + 2) := le_self_pow₀ w081952 (by omega)
  have w912261 : (100 : ℝ) ≤ Z ^ (w402844 + 2) := le_trans w610489 w650637
  have w462390 : w231743.w.w809109 ^ 10 ≤ Z ^ (w402844 + 2) := le_trans w208064 w650637
  have hn1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c'', sc', w120835, w399353, w888618, hY', hn', hT', w681963, hτ', hG', ⟨ℛ⟩⟩ :=
    w561876 w231743.w w231743.sc (Z ^ (w402844 + 2)) ⌈Z⌉₊ (w231743.h * w231743.x * Z ^ (w402844 + 2))
      (w883580.Field.v690086.w178017.w183439.mono (w := w231743.w) w562039 hS.w294370) hS.w272391 hS.w537392 w912261 w462390 w461882 hn1 w998374
      hB1 w531667 w527030
  have w677255 : (0 : ℝ) < Z ^ (w402844 + 2) := lt_of_lt_of_le one_pos (le_trans w081952 w650637)
  have w019127 : (0 : ℝ) < Z := lt_of_lt_of_le one_pos w081952
  have he'' : sc'.e = (sc'.T ^ (w402844 + 8))⁻¹ := by rw [w681963, hT']
  have w117014 : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have w050998 : w231743.x ^ 6 ≤ ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have w756540 : ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) ≤ w231743.x ^ 7 := by
    have h1 : ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) < w231743.x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have w911673 : (1 : ℝ) ≤ w231743.x ^ 6 := one_le_pow₀ hx1
    have h2 : w231743.x ^ 6 + 1 ≤ w231743.x ^ 7 := by
      rw [pow_succ]
      have h7 : w231743.x ^ 6 * 2 ≤ w231743.x ^ 6 * w231743.x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have w468394 : (0 : ℝ) < ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) w050998
  have w670949 : 0 < ⌈w231743.x ^ 6⌉₊ := by exact_mod_cast w468394
  have w273365 : w231743.x ^ (-6 : ℝ) = (w231743.x ^ 6)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have w982738 : w231743.x ^ (-7 : ℝ) = (w231743.x ^ 7)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have w410629 : w231743.η * w231743.x ^ (-7 : ℝ) ≤ w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) := by
    rw [w982738, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left w117014.le w468394 w756540
  have w926801 : w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) ≤ w231743.η * w231743.x ^ (-6 : ℝ) := by
    rw [w273365, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left w117014.le (by positivity) w050998
  have w264748 : 0 < w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) := div_pos w117014 w468394
  have w742202 : w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ) ≤ 1 / 50 :=
    le_trans (div_le_self w117014.le (by exact_mod_cast w670949)) w231743.w551512
  have hK₁ : ((⌈w231743.x ^ 6⌉₊ * w231743.K : ℕ) : ℝ) * (w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ)) = Real.log w231743.x := by
    rw [← w231743.w749008]; push_cast; field_simp
  obtain ⟨w568083, w203974, w921692, w652400⟩ := hxt w231743.x w348813 w231743.η (w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ)) w231743.h Z q₀
    (⌈w231743.x ^ 6⌉₊ * w231743.K) w767044 w264748 w742202 w231743.w835297 w410629 hK₁ hxq w998568
  have w533376 : (1 : ℝ) ≤ q₀ := le_trans hx1 hxq
  have w682630 : (1 : ℝ) ≤ w231743.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have w517258 : (q₀ : ℝ) ^ 3 ≤ Z := by
    have h3 : (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 10 := pow_le_pow_right₀ w533376 (by norm_num)
    have w754179 : (q₀ : ℝ) ^ 10 ≤ (q₀ : ℝ) ^ 10 * w231743.x ^ (4 * (a + 30)) :=
      le_mul_of_one_le_right (by positivity) w682630
    linarith
  have w563410 : (q₀ : ℝ) ^ 2 ≤ Z := le_trans (pow_le_pow_right₀ w533376 (by norm_num)) w517258
  have w717289 : 0 ≤ w231743.h * w231743.x := by positivity
  have w080981 : ∀ g : w566519, (g.K : ℝ) ≤ Z → Real.exp (g.K * g.η) ≤ Z → w231743.h * w231743.x / (Real.exp 1 * Z) ≤ g.β →
      g.β ≤ w231743.h * w231743.x → w231743.w.w451918 (w402844 + 8) sc' g := by
    intro g hK hE hb1 hb2
    obtain ⟨w499475, w638914, w691213, w613119, -, -⟩ := hβ₁ g.β hb1 hb2
    have w223238 := w883580.Field.v690086.w178017.w183439.mono (w := w231743.w) w614421 hS.w294370
    have hw : w386538 (w402844 + 8) sc' g sc'.T := by
      unfold w883580.w386538
      rw [hT', w888618, hY', w399353]
      exact ⟨le_trans hK w650637, le_trans hE w650637, w638914, w691213, w613119, hS.w537392, w223238.v879284, hS.w272391⟩
    refine ⟨⟨⟨le_of_eq he'', ?_⟩, hw⟩, hw, ?_, ?_⟩
    · rw [hτ']
      exact inv_anti₀ (pow_pos w677255 _) (le_trans (pow_le_pow_right₀ (le_trans w081952 w650637) w120835) w499475)
    · rw [hT', w399353, w888618]; exact w223238
    · rw [hT']; exact w462390
  obtain ⟨cp, hcp⟩ := w644256 w231743.w.tov166225 w231743.w.w809109 w231743.w.m0 w231743.w.w949725
  obtain ⟨s, hs, hscard⟩ := w831749 (L := L) (q₀ ^ 2)
  have w375737 : Q ≤ max Q (NumberField.discr L).natAbs := le_max_left _ _
  have w613152 : max Q (NumberField.discr L).natAbs < q₀ := by exact_mod_cast w432537
  have w016136 : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hmem : ∀ p : v921748 L, p ∈ s.filter (fun p : v921748 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨
      (p.1.P : ℕ) = Q) ↔ (max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨
      (p.1.P : ℕ) = Q := by
    intro p
    rw [Finset.mem_filter, hs]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h2
    · rintro (⟨h1, h2⟩ | h2)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr h2⟩
  set supp := s.filter (fun p : v921748 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨ (p.1.P : ℕ) = Q)
    with hsupp
  have w313177 : ∀ p ∈ supp, 5 ≤ (p.1.P : ℕ) := by
    intro p hp
    rcases (hmem p).1 hp with ⟨h1, -⟩ | h2 <;> omega
  have hleq : ∀ p ∈ supp, (p.1.P : ℕ) ≤ q₀ ^ 2 := fun p hp => (hs p).1 (Finset.mem_filter.1 hp).1
  have w341874 := fun (p : v921748 L) (hp : p ∈ supp) =>
    hxg w231743.x w218006 w231743.h Z q₀ (p.1.P : ℕ) w767044 (w313177 p hp) (hleq p hp) hxq w998568
  have w010988 : 0 < w647552 w231743.h w231743.x q₀ := by unfold w647552; positivity
  have w621937 : w231743.h * w231743.x / (Real.exp 1 * Z) ≤ w647552 w231743.h w231743.x q₀ := by
    unfold w647552
    refine div_le_div_of_nonneg_left w717289 (by positivity) ?_
    have : Z ≤ Real.exp 1 * Z := le_mul_of_one_le_left w019127.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have w611215 : w647552 w231743.h w231743.x q₀ ≤ w231743.h * w231743.x := by
    unfold w647552
    exact div_le_self w717289 (one_le_pow₀ w533376)
  have w887478 : ((w402844 + 8 : ℕ) : ℝ) ≤ sc'.T := by
    rw [hT']; exact le_trans (by exact_mod_cast w732008) w392292
  have w865228 : ∀ y : ℝ, y ≤ Z → y ≤ Real.exp (sc'.T ^ 5) := by
    intro y hy
    have h1 : Z ≤ sc'.T ^ 5 := by
      rw [hT']
      exact le_trans w650637 (le_self_pow₀ (le_trans w081952 w650637) (by norm_num))
    linarith [Real.add_one_le_exp (sc'.T ^ 5)]
  have w961628 : w231743.w.w809109 ≤ Real.exp (sc'.T ^ 5) := by
    refine w865228 _ (le_trans (le_max_left _ 1) (le_trans ?_ w286731))
    have : (1 : ℝ) ≤ 10 * w896681 := by linarith
    have h0 : (0 : ℝ) ≤ max w231743.w.w809109 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_mul_of_one_le_left h0 this
  have w072554 : sc'.G ≤ Real.exp (sc'.T ^ 5) := by
    rw [hG', hT']
    have hc : (Z ^ (w402844 + 2)) ^ c'' ≤ (Z ^ (w402844 + 2)) ^ c' := pow_le_pow_right₀ (le_trans w081952 w650637) w120835
    calc w231743.h * w231743.x * Z ^ (w402844 + 2) * (Z ^ (w402844 + 2)) ^ c''
        ≤ w231743.h * w231743.x * Z ^ (w402844 + 2) * (Z ^ (w402844 + 2)) ^ c' :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg w717289 w677255.le)
      _ = w231743.h * w231743.x * (Z ^ (w402844 + 2)) ^ (c' + 1) := by ring
      _ ≤ _ := w133359
  let G : ∀ p : v921748 L, p ∈ supp → w566519 := fun p hp =>
    w312371 w231743.x a w231743.h q₀ (p.1.P : ℕ) w010988 (w341874 p hp).1 (w341874 p hp).2.1
  have w868830 : ∀ p (hp : p ∈ supp), w231743.w.w451918 (w402844 + 8) sc' (G p hp) := fun p hp =>
    w080981 _ (w341874 p hp).2.2.2.2.2.2.2.1 (w341874 p hp).2.2.2.2.2.2.2.2.1 w621937 w611215
  have w314482 : ∀ g : w566519, g.β ≤ w231743.h * w231743.x → g.β * sc'.T ≤ w231743.h * w231743.x * Z ^ (w402844 + 2) := by
    intro g hg
    rw [hT']
    exact mul_le_mul_of_nonneg_right hg w677255.le
  have w472310 : ∀ p : v921748 L, ∃ S : w379801 w231743.w.tov166225 cp p, ∀ hp : p ∈ supp,
      S.len ≤ Real.exp ((sc'.T ^ 5) ^ w896681 * w896681) ∧
      Indep S (w156205 ℛ (G p hp)) ((G p hp).β * Z).toNNReal sc'.T
        (w896681 * max w231743.w.w809109 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))) := by
    intro p
    by_cases hp : p ∈ supp
    · obtain ⟨hA1, w120795⟩ := (hβ₁ _ w621937 w611215).2.2.2.2
      obtain ⟨S, h1, h2⟩ := w794629 ℛ w410505 hcp p (G p hp) Z (by omega) w887478 he''
        (by rw [w888618, hY']; exact w726002) (w868830 p hp) (w314482 _ w611215) hA1 (by rw [hT']; exact w120795) w072554 w961628
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(w221966 hcp p).some, fun h => absurd h hp⟩
  have w639283 : (0 : ℝ) < q₀ := by linarith
  have hu : (0 : ℝ) < (q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 := mul_pos (pow_pos w639283 _) (pow_pos (by linarith) _)
  have w708448 : (q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 ≤ w231743.q := by rw [hS.n_eq]; exact w985840
  obtain ⟨r', w043897, w268677⟩ := w541882 (by omega : 2 ≤ Q) hu w708448
  have hℓ : 0 ≤ Real.exp ((sc'.T ^ 5) ^ w896681 * w896681) := (Real.exp_pos _).le
  have hcard : (supp.card : ℝ) ≤ Z := by
    have h1 : (supp.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (Module.finrank ℚ L : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h3 := hscard
    rw [h2] at h3
    push_cast at h3
    linarith
  have w383075 : v384309 (fun p => Classical.choose (w472310 p)) supp ≤
      Real.exp (Z ^ (5 * (w402844 + 2) * ⌈w896681⌉₊ + 1)) := by
    have h1 := w620454 (fun p => Classical.choose (w472310 p)) supp hℓ (M := (q₀ : ℝ) ^ 2)
      (fun p hp => by exact_mod_cast hleq p hp) (fun p hp => ((Classical.choose_spec (w472310 p)) hp).1)
    refine le_trans h1 (le_trans ?_ w962453)
    have w308160 : 0 ≤ Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ w896681 * w896681) :=
      mul_nonneg (Real.log_nonneg (one_le_pow₀ w533376)) hℓ
    calc (supp.card : ℝ) * (Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ w896681 * w896681))
        ≤ Z * (Z * Real.exp ((sc'.T ^ 5) ^ w896681 * w896681)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right w328375 hℓ) w308160 w019127.le
      _ = Z ^ 2 * Real.exp (((Z ^ (w402844 + 2)) ^ 5) ^ w896681 * w896681) := by rw [hT']; ring
  refine ⟨{
    I_pos := hI
    w904357 := hA
    w128842 := ha
    w225735 := hβ₀
    w002751 := w183792
    w423972 := w375737
    w155178 := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    w984533 := w308868
    w059889 := w132349 (w937059 w231743.w) (le_max_left _ _)
    w146648 := le_max_right _ _
    w931760 := le_trans (le_max_right _ _) hc
    w867972 := w317558
    w325845 := hQp
    w201351 := w543909
    M₀ := ⌈w231743.x ^ 6⌉₊
    w309291 := w670949
    w732756 := w410629
    w020665 := w926801
    q₀ := q₀
    w639599 := w244112
    w116731 := w200744
    w313123 := w211798
    w993878 := w391107
    Z := Z
    w357577 := le_of_eq rfl
    w319990 := w776354
    w472339 := w610489
    sc' := sc'
    B' := w231743.h * w231743.x * Z ^ (w402844 + 2)
    w229224 := w402844 + 8
    ℛ := ℛ
    w120267 := hT'
    n'_eq := hn'
    w447921 := w399353
    w830005 := w888618
    Y'_eq := hY'
    w490487 := w208064
    w941426 := by rw [hn']; exact Nat.le_ceil _
    w717163 := by rw [w888618]; exact w246737
    w003863 := by rw [hY']; exact w079372
    w101647 := w613152
    w723118 := w658687
    w957347 := by rw [hT']; exact w787238
    w351637 := by omega
    e'_eq := he''
    w174030 := by
      calc w231743.sc.e ≤ (w231743.sc.T ^ c)⁻¹ := hS.w174030
        _ ≤ ((Z ^ (w402844 + 2)) ^ (w402844 + 8 + 2))⁻¹ := w575868
        _ = sc'.e / sc'.T ^ 2 := by rw [w681963, hT', pow_add, mul_inv, div_eq_mul_inv]
    w390990 := w637693 w231743.x (w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ)) w231743.h q₀ (⌈w231743.x ^ 6⌉₊ * w231743.K) w767044 w264748 w742202
    w582575 := w316942 w231743.x (w231743.η / ((⌈w231743.x ^ 6⌉₊ : ℕ) : ℝ)) q₀
    w607622 := rfl
    w163319 := rfl
    w229732 := w568083
    w365417 := w203974
    w767447 := by
      refine w080981 _ w921692 w652400 (le_trans ?_ w568083) (le_trans w203974 (div_le_self w717289 (one_le_pow₀ w533376)))
      refine div_le_div_of_nonneg_left w717289 (by positivity) ?_
      exact mul_le_mul_of_nonneg_left w563410 (Real.exp_pos 1).le
    w154261 := w314482 _ (le_trans w203974 (div_le_self w717289 (one_le_pow₀ w533376)))
    w056567 := rfl
    cp := cp
    w120706 := fun p => Classical.choose (w472310 p)
    supp := supp
    mem_supp := hmem
    β := w647552 w231743.h w231743.x q₀
    β_eq := rfl
    γ := w896681 * max w231743.w.w809109 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
    pl := fun p hp => {
      w982104 := w313177 p hp
      pow_le := by
        rw [w320291 w231743.w.tov166225]
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) w124659
        exact_mod_cast hleq p hp
      w196953 := Classical.choose (w752037 p)
      frob := Classical.choose_spec (w752037 p)
      g := G p hp
      w654594 := w868830 p hp
      w989337 := w314482 _ w611215
      w755441 := (w341874 p hp).2.2.2.2.2.2.2.1
      w419725 := (w341874 p hp).2.2.2.2.2.2.2.2.1
      N₁ := w419642 w231743.x a
      m₁ := w084488 w231743.x a (p.1.P : ℕ)
      w646443 := w317252 w231743.x a q₀ (p.1.P : ℕ)
      w477225 := (w341874 p hp).2.2.1
      w132638 := (w341874 p hp).2.2.2.1
      w940696 := (w341874 p hp).2.2.2.2.1
      w530073 := (w341874 p hp).2.2.2.2.2.1
      w484530 := (w341874 p hp).2.2.2.2.2.2.1
      w749008 := rfl
      υ := w970537 w231743.sc.lo (p.1.P : ℕ)
      w512968 := by rw [w888618]; exact (w318857 w206306 (by have := w313177 p hp; omega)).1
      w059964 := by rw [w888618]; exact (w318857 w206306 (by have := w313177 p hp; omega)).2
      γ := w896681 * max w231743.w.w809109 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
      w104467 := by
        have h1 : (0 : ℝ) < max w231743.w.w809109 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : (0 : ℝ) < sc'.T := by rw [hT']; exact w677255
        have h3 : (0 : ℝ) < sc'.e := by rw [he'']; positivity
        have h4 : (0 : ℝ) < w896681 := by linarith
        positivity
      indep := ((Classical.choose_spec (w472310 p)) hp).2 }
    w174129 := fun _ _ => rfl
    w171088 := fun _ _ => rfl
    w968816 := fun _ _ => rfl
    w067251 := fun _ _ => rfl
    w048497 := fun p hp => (w341874 p hp).2.2.2.2.2.2.2.2.2.1
    w183221 := fun p hp => (w341874 p hp).2.2.2.2.2.2.2.2.2.2
    w487660 := fun p hp => ⟨by show w402844 ≤ w402844 + 8; omega,
      by show Z ^ w402844 ≤ sc'.T; rw [hT']; exact pow_le_pow_right₀ w081952 (by omega),
      by
        show w896681 * max w231743.w.w809109 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2)) ≤ (sc'.T ^ w402844)⁻¹
        rw [w681963, hT']; exact hγ⟩
    w064146 := w383075
    r' := r'
    w488351 := by rw [mul_assoc]; exact w043897
    w241510 := by rw [mul_assoc]; exact w268677 }⟩

end w920300
