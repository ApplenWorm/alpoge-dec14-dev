module
public import P.M94356
public import P.M60377
public import P.M49236
public import P.M06258
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.v992012.w451509

open w351061 NumberField Height MvPolynomial Module w439130.V.w618655
open scoped IntermediateField.algebraAdjoinAdjoin

namespace w101074

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (he : w536890 e t) :
    w536890 e' t :=
  let ⟨H, hH, hb, hz⟩ := he
  ⟨H, hH, w450958.w586498 h hb, hz⟩

theorem w557432 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {u : K} (hu : u ∈ z.A) :
    z.val u = z.φ ⟨u, hu⟩ := by
  simp [w439130.V.v294081.val, hu]

theorem w921950 {K F ι : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {u : ι → K} (hu : ∀ i, u i ∈ z.A)
    (c : MvPolynomial ι ℤ) : aeval u c ∈ z.A ∧ z.val (aeval u c) = aeval (fun i => z.val (u i)) c := by
  let u' : ι → z.A := fun i => ⟨u i, hu i⟩
  have h1 : aeval u c = ((aeval u' c : z.A) : K) := (comp_aeval_apply (f := u') z.A.subtype.toIntAlgHom c).symm
  have hm : aeval u c ∈ z.A := h1 ▸ (aeval u' c).2
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  have h2 : (⟨aeval u c, hm⟩ : z.A) = aeval u' c := Subtype.ext h1
  have h3 : z.φ (aeval u' c) = aeval (fun i => z.φ.toIntAlgHom (u' i)) c := comp_aeval_apply (f := u') z.φ.toIntAlgHom c
  rw [h2, h3]
  exact congrArg (fun v => aeval v c) (funext fun i => (w557432 z (hu i)).symm)

theorem v939105 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {u v : K} (hu : u ∈ z.A) (w573381 : v ∈ z.A) :
    z.val (u * v) = z.val u * z.val v := by
  rw [w557432 z (z.A.mul_mem hu w573381), w557432 z hu, w557432 z w573381, ← map_mul]
  rfl

theorem v422543 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) {u : K} (hu : u ∈ z.A)
    (hi : u⁻¹ ∈ z.A) (h0 : u ≠ 0) : z.val u ≠ 0 := by
  intro h
  have h1 := v939105 z hu hi
  rw [mul_inv_cancel₀ h0, w557432 z z.A.one_mem, h, zero_mul] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

theorem v767216 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

theorem w468602 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem w847821 {σ K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem v748800 {G : ℕ → ℕ} (w727006 : v074912.v602443 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : w260337 g P T) (hn : P.n + 1 ≤ G g) (hg : g ≤ G g) {r : Fin P.n → P.K}
    (hr : AlgebraicIndependent ℚ r) (hrs : ∀ i, w854558 (G g) (P.x ∘ T) (r i)) (b : Fin (P.M + 1)) :
    ∃ H : MvPolynomial (Option (Fin P.n)) ℤ, H ≠ 0 ∧ v992012 (G (G g)) H ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) r) H = 0 := by
  let E : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have w887369 : E.w889322 (G g) (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_fin]
      exact hn
    · rintro (_ | i)
      · exact w211533 hg (hP.2.2.1 b)
      · exact hrs i
  have w578199 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    intro h
    have ht := (hr.option_iff_transcendental (P.x b)).1 h
    rw [← IntermediateField.transcendental_adjoin_iff] at ht
    exact ht ((w545723 P r hr).isAlgebraic (P.x b))
  exact w727006.2.2.1 E (G g) _ _ w887369 w578199

end w101074

open w101074 in
theorem w029522 : w101074 := by
  classical
  intro G G' hL w727006 point root g P T f hP hind hq
  have hG : w767388 G := hL.1
  have w974735 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.w324033 h le_rfl
  have hr1 : 0 < P.r := by
    obtain ⟨j, _⟩ := P.proper
    exact j.pos
  have w715728 : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have w839725 : g < G^[1] g := hG.v269580 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hP.1; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hP.1; omega
  have hg2 : g + P.n * g ≤ G^[2] g := by
    have := hG.v904578 (i := 1) hn1 w839725.le
    calc g + P.n * g = (P.n + 1) * g := by ring
      _ ≤ _ := this
  choose a b ha hb w055743 hab using hq
  obtain ⟨p, hp⟩ : ∃ p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ,
      ∀ i, p i = a i * ∏ j ∈ Finset.univ.erase i, b j := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : P.K, q = (∏ j, aeval P.x (b j)) / f 0 := ⟨_, rfl⟩
  have w114966 : ∀ i, q * f i = aeval P.x (p i) := by
    intro i
    rw [hp, hq, map_mul, map_prod, ← hab i,
      ← Finset.mul_prod_erase Finset.univ (fun j => aeval P.x (b j)) (Finset.mem_univ i)]
    ring
  have hpb : ∀ i, v992012 (G^[2] g) (p i) := by
    intro i
    rw [hp]
    have h1 := w450958.w248387 (ha i) (w450958.w524220 (Finset.univ.erase i) b fun j _ => hb j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    exact w450958.w586498 hg2 h1
  refine ⟨p, q, fun i => ⟨w450958.w586498 (hL.le (i := 2) le_rfl (by norm_num)) (hpb i), w114966 i⟩, ?_⟩
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hr
  let E : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hx : ∀ l, w854558 g (P.x ∘ T) (P.x l) := hP.2.2.1
  have hxm : ∀ {e}, g ≤ e → ∀ l, w854558 e (P.x ∘ T) (P.x l) := fun he l => w211533 he (hx l)
  have hrs : ∀ i, w854558 (G g) (P.x ∘ T) (r i) := fun i =>
    (w727006.2.1 E g (Fin (P.M + 1))).1 P.x (r i) hx ⟨a i.succ, b i.succ, ha _, hb _, w055743 _, hab _⟩
  choose H w152520 w954584 w387121 using fun l => v748800 w727006 hP hn1 w839725.le hind hrs l
  obtain ⟨R, hR⟩ : ∃ R : Fin (P.M + 1) → Polynomial (MvPolynomial (Fin P.n) ℤ),
      ∀ l, R l = optionEquivLeft ℤ (Fin P.n) (H l) := ⟨_, fun _ => rfl⟩
  have w221876 : ∀ l, R l ≠ 0 := fun l => by
    rw [hR]
    exact (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin P.n)).injective).2 (w152520 l)
  have hRb : ∀ l, w596923 (G^[2] g) (R l) := fun l => by
    rw [hR]
    exact w450958.w670129 (w954584 l)
  have w652731 : ∀ l, aeval r (R l).leadingCoeff ≠ 0 := fun l =>
    w847821 hind (Polynomial.leadingCoeff_ne_zero.2 (w221876 l))
  have w775088 : ∀ {ι : Type} (w : ι → P.K) (v : P.K), (∀ l, w854558 (G^[2] g) (P.x ∘ T) (w l)) →
      w913216 (G^[2] g) w v → w854558 (G^[3] g) (P.x ∘ T) v := fun w v hw w573381 =>
    (w727006.2.1 E (G^[2] g) _).1 w v hw w573381
  have hinv : ∀ {ι : Type} (w : ι → P.K) (c : MvPolynomial ι ℤ), v992012 (G^[2] g) c →
      (∀ l, w854558 (G^[2] g) (P.x ∘ T) (w l)) → w854558 (G^[3] g) (P.x ∘ T) (aeval w c)⁻¹ := by
    intro ι w c hc hw
    have h1 : v992012 (G^[2] g) (C 1 : MvPolynomial ι ℤ) := w450958.w191211 (by simpa using Nat.one_le_two_pow)
    by_cases h0 : aeval w c = 0
    · rw [h0, inv_zero]
      exact w775088 w 0 hw ⟨0, C 1, w450958.w231464 _, h1, by simp, by simp⟩
    · exact w775088 w _ hw ⟨C 1, c, h1, hc, h0, by simp [h0]⟩
  let 𝒢 : Finset P.K := Finset.univ.image r ∪
    insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
  have w794032 : Field.w133511 (G^[3] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have c1 : (Finset.univ.image r).card ≤ P.n := Finset.card_image_le.trans (by simp)
      have c2 : (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹).card ≤ P.M + 1 :=
        Finset.card_image_le.trans (by simp)
      have w915672 := Finset.card_union_le (Finset.univ.image r)
        (insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹))
      have w905775 := Finset.card_insert_le (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
      have h1 : P.n + 1 + (P.M + 1) ≤ G^[2] g := hG.v707039 (i := 1) hn1 hM1
      have h2 := w974735 (show 2 ≤ 3 by norm_num)
      change (Finset.univ.image r ∪ insert (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)).card ≤ G^[3] g
      omega
    · intro v w573381
      simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at w573381
      rcases w573381 with ⟨i, rfl⟩ | rfl | ⟨l, rfl⟩
      · exact w211533 (w974735 (by norm_num : 1 ≤ 3)) (hrs i)
      · exact hinv P.x (p 0) (hpb 0) (hxm (w974735 (by norm_num : 0 ≤ 2)))
      · exact hinv r _ ((hRb l).2 _) fun i => w211533 (w974735 (by norm_num : 1 ≤ 2)) (hrs i)
  have w887369 : E.w889322 (G^[3] g) P.x := by
    refine ⟨?_, ?_, hxm (w974735 (by norm_num : 0 ≤ 3))⟩
    · change Fintype.card (Fin P.n) ≤ _
      have := w974735 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
    · have := w974735 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
  obtain ⟨h, w513270, w767044, w167635⟩ := point E (G^[3] g) (Fin (P.M + 1)) P.x 𝒢 w887369 P.w501751 w794032
  obtain ⟨N, w595136, w285842, w990699⟩ := w727006.2.2.2.2.2.2.2.2.1 E (G (G^[3] g)) (Fin (P.M + 1)) P.x T h rfl
    (hxm (w974735 (by norm_num : 0 ≤ 4))) w513270 w767044
  intro F _ _ y hy
  by_cases hyh : aeval y h = 0
  · left
    exact ⟨N, w595136, w450958.w586498 (hL.le (i := 5) le_rfl (by norm_num)) w285842, w990699 F y hy hyh⟩
  right
  obtain ⟨z, w893298, hzx⟩ := w167635 F y hy hyh
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have w207605 : ∀ i, r i ∈ z.A := fun i =>
    w893298 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have w840784 : ∀ j, aeval P.x (p j) ∈ z.A ∧ z.val (aeval P.x (p j)) = aeval y (p j) := by
    intro j
    obtain ⟨h1, h2⟩ := w921950 z hxA (p j)
    exact ⟨h1, h2.trans (congrArg (fun v => aeval v (p j)) (funext fun l => (hzx l).2))⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin P.n → F, w = fun i => z.val (r i) := ⟨_, rfl⟩
  have hwq : ∀ i, w i = aeval y (p i.succ) / aeval y (p 0) := by
    intro i
    have w029106 : f 0 ≠ 0 := fun h0 => hind.ne_zero i (by simp [hr, h0])
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← w114966, hq, div_mul_cancel₀ _ w029106]
      exact Finset.prod_ne_zero_iff.2 fun j _ => w055743 j
    have w120238 : (aeval P.x (p 0))⁻¹ ∈ z.A :=
      w893298 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 : aeval y (p 0) ≠ 0 := by
      rw [← (w840784 0).2]
      exact v422543 z (w840784 0).1 w120238 hp0
    have hrel : r i * aeval P.x (p 0) = aeval P.x (p i.succ) := by
      rw [← w114966, ← w114966, hr]
      field_simp
    have h1 := v939105 z (w207605 i) (w840784 0).1
    rw [hrel, (w840784 0).2, (w840784 i.succ).2] at h1
    rw [hw]
    exact eq_div_of_mul_eq hy0 h1.symm
  set L := logHeight fun j => aeval y (p j) with w842274
  have w291673 : ∀ i, ht (w i) ≤ L / finrank ℚ F := by
    intro i
    rw [ht, hwq i, logHeight₁_div_eq_logHeight]
    gcongr
    have h1 : (![aeval y (p i.succ), aeval y (p 0)] : Fin 2 → F) = (fun j => aeval y (p j)) ∘ ![i.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [h1]
    exact logHeight_comp_le _ _
  have w432456 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (w i)) := by
    intro l
    have w970366 := w921950 z w207605 (R l).leadingCoeff
    have hci : (aeval r (R l).leadingCoeff)⁻¹ ∈ z.A :=
      w893298 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    have w351557 : aeval w ((R l).coeff (R l).natDegree) ≠ 0 := by
      rw [hw, ← Polynomial.leadingCoeff, ← w970366.2]
      exact v422543 z w970366.1 hci (w652731 l)
    have hu : ∀ o : Option (Fin P.n), o.elim (P.x l) r ∈ z.A := by
      rintro (_ | i)
      · exact hxA l
      · exact w207605 i
    have h0 : z.val (aeval (fun o : Option (Fin P.n) => o.elim (P.x l) r) (H l)) =
        aeval (fun o : Option (Fin P.n) => z.val (o.elim (P.x l) r)) (H l) := (w921950 z hu (H l)).2
    rw [w387121 l, v767216] at h0
    have w990265 : (fun o : Option (Fin P.n) => o.elim (y l) w) = fun o => z.val (o.elim (P.x l) r) := by
      funext o
      cases o <;> simp [(hzx l).2, hw]
    have heval : (R l).eval₂ (aeval w).toRingHom (y l) = 0 := by
      rw [hR, w468602, w990265, ← h0]
    exact root (G^[2] g) F (Fin P.n) w (y l) (R l) (hRb l) ⟨_, w351557⟩ heval
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have w262360 : 0 ≤ L := logHeight_nonneg _
  have w721131 : ∀ l, logHeight₁ (y l) ≤ (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) := by
    intro l
    have h1 : ∑ i, ht (w i) ≤ P.n * (L / finrank ℚ F) := by
      calc ∑ i, ht (w i) ≤ ∑ _i : Fin P.n, L / finrank ℚ F := Finset.sum_le_sum fun i _ => w291673 i
        _ = P.n * (L / finrank ℚ F) := by simp
    have h2 : ht (y l) ≤ G (G^[2] g) * (1 + P.n * (L / finrank ℚ F)) := (w432456 l).trans (by gcongr)
    have w352298 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]
      field_simp
    have w819175 : (0 : ℝ) ≤ G (G^[2] g) := Nat.cast_nonneg _
    have w143865 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    rw [w352298]
    calc (finrank ℚ F : ℝ) * ht (y l) ≤ finrank ℚ F * (G (G^[2] g) * (1 + P.n * (L / finrank ℚ F))) := by
          gcongr
      _ = G (G^[2] g) * (finrank ℚ F + P.n * L) := by
          field_simp
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg w819175 w143865) hd.le, mul_nonneg w819175 w262360]
  have w619423 : (P.M + 1) * ((P.n + 1) * G (G^[2] g)) ≤ G' g := by
    have e1 : (P.n + 1) * G (G^[2] g) ≤ G^[4] g := hG.v904578 (i := 3) (hn1.trans (w974735 (by norm_num))) le_rfl
    exact hL.le (hG.v904578 (i := 4) (hM1.trans (w974735 (by norm_num))) e1) (by norm_num)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := w243799 y
    _ ≤ ∑ _l : Fin (P.M + 1), (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) :=
        Finset.sum_le_sum fun l _ => w721131 l
    _ = (((P.M + 1) * ((P.n + 1) * G (G^[2] g)) : ℕ) : ℝ) * (finrank ℚ F + L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ G' g * (finrank ℚ F + L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast w619423) (by positivity)

end w439130.V.v992012.w451509
