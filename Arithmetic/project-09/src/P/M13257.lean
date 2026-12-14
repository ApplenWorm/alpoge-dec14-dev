import P.M36418

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580

namespace w000834

theorem w654288 {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : j < k) :
    (List.ofFn F).getD j d = F ⟨j, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem w652772 {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : k ≤ j) :
    (List.ofFn F).getD j d = d := by
  simp [List.getD_eq_getElem?_getD, not_lt.mpr h]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem w325173 : (fun l => (List.ofFn (w975244 N η T)).getD l 0) = w975862 N η T := by
  funext l
  rcases lt_or_ge l T.length with h | h
  · rw [w654288 _ _ h, w519908 N η T h]
  · rw [w652772 _ _ h, w975862, w216624 _ _ h]

theorem w219833 {σ : Type} (v : σ → w742652 N η) (P : MvPolynomial σ ℤ) :
    ((aeval v P : w742652 N η) : ℂ) = aeval (fun k => (v k : ℂ)) P :=
  w104209 (w742652 N η).val.toRingHom v P

end w000834

open w000834 in
theorem w664822 : w000834 := by
  intro w686387 w634891 w269173 N T Q η w172530 hT hgen hQ w728969
  have hB := w465704 w686387 hT hgen hQ
  obtain ⟨⟨δ, hδ⟩, w940577⟩ := w634891 (w742652 N η) T.length (w975244 N η T) hB
  obtain ⟨M, m, x, f, hx0, hxb, hη, hind, w477261⟩ := w269173 (w742652 N η) T.length N δ
    (fun i : Fin N => w003080 N η i) (List.length_pos_iff.mpr w172530) (w732841 N η) w728969
  have w816854 : IsTranscendenceBasis ℚ fun i : Fin T.length => f i.succ / f 0 :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge
  have w336455 := (w634891 (w742652 N η) T.length _ w816854).2
  obtain ⟨D, hD, hP⟩ := w181075 w686387 hT hQ x
  choose P hP using hP
  obtain ⟨Dc, w058356⟩ := v281767 w686387 D
  choose w719490 hPc using fun j => v281767 w686387 (P j)
  choose w270133 w131366 using fun j => w940577 (x j)
  simp only [w325173] at w131366
  choose w007812 w797648 using fun l => w336455 (w975244 N η T l)
  have htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← w732841 N η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hη i with h | ⟨j, h⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  choose A B hAB using fun i => w127794 x (htop ▸ IntermediateField.mem_top (x := f i))
  choose w751243 w539986 using fun i => v281767 w686387 (rename Fin.val (A i))
  choose w708367 hBc using fun i => v281767 w686387 (rename Fin.val (B i))
  choose e U hU using fun i b => w622185 (fun j => x j / x b) _ (w477261 i b)
  choose Uc hUc using fun i b I => v281767 w686387 (rename Fin.val (U i b I))
  obtain ⟨c, hc⟩ : ∃ c : w838412, c = (Dc, List.ofFn w719490, List.ofFn w270133, m, List.ofFn (fun i => (w751243 i, w708367 i)),
      List.ofFn w007812, List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
        (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ)))) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hc1 : c.1 = Dc := by rw [hc]
  have w009678 : c.2.1 = List.ofFn w719490 := by rw [hc]
  have hc3 : c.2.2.1 = List.ofFn w270133 := by rw [hc]
  have w148024 : c.2.2.2.1 = m := by rw [hc]
  have w377287 : c.2.2.2.2.1 = List.ofFn (fun i => (w751243 i, w708367 i)) := by rw [hc]
  have w833170 : c.2.2.2.2.2.1 = List.ofFn w007812 := by rw [hc]
  have w704080 : c.2.2.2.2.2.2 = List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
      (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ))) := by rw [hc]
  have w816570 : (fun k => (w975862 N η T k : ℂ)) = v918387 T η := funext (w812156 N η T hT)
  have w729648 : c.1.val (v918387 T η) = (aeval (w975862 N η T) D : ℂ) := by
    rw [hc1, w058356, w219833, w816570]
  have w539262 : v189870 (1 / c.1.val (v918387 T η)) (v918387 (List.range N) η) =
      fun k => ((v189870 (aeval (w975862 N η T) D)⁻¹ (w003080 N η) k : w742652 N η) : ℂ) := by
    funext k
    cases k with
    | zero => simp [w729648]
    | succ k => exact (congrFun (w373285 N η) k).symm
  have w721131 : ∀ j : Fin (M + 1), c.v724479 N T η j = x j := by
    intro j
    rw [w838412.v724479, w539262, w009678, w654288 _ _ j.2, hPc, ← w219833, hP]
  have w380983 : ∀ j : Fin (M + 1),
      v189870 (c.v724479 N T η j) (v918387 T η) = fun k => ((v189870 (x j) (w975862 N η T) k : w742652 N η) : ℂ) := by
    intro j
    funext k
    cases k with
    | zero => exact w721131 j
    | succ k => exact (w812156 N η T hT k).symm
  have w784412 : ∀ (l : Fin T.length) (j : Fin (M + 1)), c.v739766 N T η l j = (δ l (x j) : ℂ) := by
    intro l j
    have h0 : aeval (v189870 (x j) (w975862 N η T)) ((w270133 j).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 := by
      rw [← (w686387 (w270133 j) []).2.2.2.2.2.1]
      exact (w131366 j).1
    have h1 : aeval (v189870 (x j) (w975862 N η T)) (pderiv 0 ((w270133 j).val (X : ℕ → MvPolynomial ℕ ℤ))) ≠ 0 := by
      rw [← w572598 w686387]
      exact (w131366 j).2
    have w197245 := w058739 (δ l) (w975862 N η T) T.length l l.2
      (fun k hk => by rw [w975862, w216624 _ _ hk])
      (fun k hk => by rw [w519908 N η T hk, hδ]; simp [Fin.ext_iff]) _ (x j) h0
    have w107972 : δ l (x j) = -aeval (v189870 (x j) (w975862 N η T)) (pderiv ((l : ℕ) + 1) ((w270133 j).val (X : ℕ → MvPolynomial ℕ ℤ))) /
        aeval (v189870 (x j) (w975862 N η T)) (pderiv 0 ((w270133 j).val (X : ℕ → MvPolynomial ℕ ℤ))) := by
      field_simp
      linear_combination w197245
    rw [w838412.v739766, hc3, w654288 _ _ j.2, w380983 j, ← v768383, ← v768383, w572598 w686387,
      w572598 w686387, w107972]
    push_cast
    ring
  have w346771 : ∀ (b : Fin (M + 1)) (I : Fin T.length → Fin (M + 1)),
      c.v015178 N T η b (List.ofFn fun a => (I a : ℕ)) = ((v882934 ⇑δ fun a => x (I a) / x b : w742652 N η) : ℂ) := by
    intro b I
    rw [w838412.v015178, v882934]
    refine Eq.trans ?_ (RingHom.map_det (w742652 N η).val.toRingHom _).symm
    congr 1
    ext a l
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [w654288 _ _ a.2, w784412 l (I a), w784412 l b, w721131 (I a), w721131 b, Derivation.leibniz_div]
    have hb : (x b : ℂ) ≠ 0 := by exact_mod_cast hxb b
    simp only [smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val]
    push_cast
    field_simp
  have w365541 : ∀ i : Fin (T.length + 1), c.v489398 N T η i = f i := by
    intro i
    rw [w838412.v489398, w377287, w654288 _ _ i.2]
    dsimp only
    rw [w539986, hBc, aeval_rename, aeval_rename,
      show c.v724479 N T η ∘ Fin.val = fun j : Fin (M + 1) => (x j : ℂ) from funext w721131,
      ← w219833, ← w219833, hAB i]
    norm_cast
  unfold w838412.v225906
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w729648]
    exact_mod_cast hD
  · have := w721131 0
    simp only [Fin.val_zero] at this
    rw [this, hx0]
    rfl
  · rw [w009678, hc3, List.length_ofFn, List.length_ofFn]
  · intro j hj
    rw [w009678, List.length_ofFn] at hj
    refine ⟨?_, ?_⟩
    · rw [w721131 ⟨j, hj⟩]
      exact_mod_cast hxb ⟨j, hj⟩
    · unfold w157996
      rw [hc3, w654288 _ _ hj, w380983 ⟨j, hj⟩, ← v768383, ← v768383]
      exact ⟨by exact_mod_cast (w131366 _).1, by exact_mod_cast (w131366 _).2⟩
  · intro i hi
    rcases hη ⟨i, hi⟩ with h | ⟨j, h⟩
    · left
      rw [← w740365 N η hi, h]
      rfl
    · right
      refine ⟨j, by rw [w009678, List.length_ofFn]; exact j.2, ?_⟩
      rw [w721131 j, ← w740365 N η hi, h]
  · intro l hl
    unfold w157996
    have key : v189870 (v918387 T η l) (v918387 (List.range T.length) fun i => c.v489398 N T η (i + 1) / c.v489398 N T η 0) =
        fun k => ((v189870 (w975244 N η T ⟨l, hl⟩) (fun k => (List.ofFn fun i : Fin T.length => f i.succ / f 0).getD k 0) k :
          w742652 N η) : ℂ) := by
      funext k
      cases k with
      | zero =>
        rw [v176007, v176007, ← w519908 N η T hl, w812156 N η T hT]
      | succ k =>
        rw [v260245, v260245]
        rcases lt_or_ge k T.length with hk | hk
        · have h0 : c.v489398 N T η 0 = f 0 := w365541 0
          rw [w757863 _ _ hk, w654288 _ _ hk, w365541 ⟨k + 1, by omega⟩, h0]
          push_cast
          rfl
        · rw [w216624 _ _ (by simpa using hk), w652772 _ _ (by simpa using hk)]
          rfl
    rw [w833170, w654288 _ _ hl, key, ← v768383, ← v768383]
    exact ⟨by exact_mod_cast (w797648 _).1, by exact_mod_cast (w797648 _).2⟩
  · intro i hi b hb
    rw [w009678, List.length_ofFn] at hb
    dsimp only
    rw [w704080, w654288 _ _ hi, w654288 _ _ hb]
    dsimp only
    rw [w148024, List.map_map, Finset.sum_map_toList, w365541 ⟨i, hi⟩]
    have hU' := congrArg (fun z : w742652 N η => (z : ℂ)) (hU ⟨i, hi⟩ ⟨b, hb⟩)
    push_cast at hU'
    rw [hU']
    refine Finset.sum_congr rfl fun I _ => ?_
    have w502249 : (fun j => c.v724479 N T η j / c.v724479 N T η b) ∘ Fin.val =
        fun j : Fin (M + 1) => ((x j / x ⟨b, hb⟩ : w742652 N η) : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      rw [w721131 j, w721131 ⟨b, hb⟩]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hUc, aeval_rename, w502249, ← w219833, w858414]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [w654288 _ _ k.2, w346771 ⟨b, hb⟩]

end w439130.w824234
