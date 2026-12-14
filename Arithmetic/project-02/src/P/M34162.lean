import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w595542

theorem w968506 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (w951798 (Option ι) PUnit g g' H H).1 h hB, hz⟩

theorem w661011 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g : ℕ} (hg : 2 ≤ g)
    (H : MvPolynomial (Option ι) ℤ) (hH : H ≠ 0) (hB : v992012 2 H)
    (hz : aeval (fun o : Option ι => o.elim x y) H = 0) : w854558 g y x :=
  ⟨H, hH, (w951798 (Option ι) PUnit 2 g H H).1 hg hB, hz⟩

theorem w161162 {ι L : Type} [CommRing L] {y : ι → L} {g : ℕ} (hg : 2 ≤ g) (i : ι) :
    w854558 g y (y i) := by
  refine w661011 hg (X none - X (some i)) ?_ ?_ ?_
  · exact sub_ne_zero.2 ((MvPolynomial.X_injective (σ := Option ι) (R := ℤ)).ne (by simp))
  · rw [sub_eq_add_neg]
    have h1 := (w951798 (Option ι) PUnit 1 1 (X none) (X none)).2.2.1
    exact (w951798 (Option ι) PUnit 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (h1 none)
      ((w951798 (Option ι) PUnit 1 1 (X (some i)) 0).2.2.2.2.1 (h1 (some i)))
  · simp

theorem w828935 {ι L : Type} [CommRing L] {y : ι → L} {g : ℕ} (hg : 2 ≤ g) (c : ℤ)
    (hc : c.natAbs ≤ 2) : w854558 g y (c : L) := by
  refine w661011 hg (X none - C c) ?_ ?_ ?_
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ : Option ι => (c + 1 : ℤ))) h
    simp at this
  · rw [sub_eq_add_neg]
    have h1 := (w951798 (Option ι) PUnit 1 1 (X none) (X none)).2.2.1
    exact (w951798 (Option ι) PUnit 1 1 (X none) (-C c)).2.2.2.2.2.1 (h1 none)
      ((w951798 (Option ι) PUnit 1 1 (C c) 0).2.2.2.2.1
        ((w951798 (Option ι) PUnit 1 1 (X none) 0).2.2.2.1 c (by simpa using hc)))
  · simp

abbrev w328027 {n : ℕ} (X : w523590 n) : w198150 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem w051402 {n : ℕ} (X : w523590 n) : w927390 X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold w927390
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem w162699 {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have w573381 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ w573381]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ w573381

variable {G : ℕ → ℕ}

theorem w986272 (hG : w439130.V.w618655.w767388 G) (hL : v074912.v602443 G) {n s : ℕ} (X : w523590 n)
    (hn : n ≤ s) (u : Fin n → X.K) (hu : ∀ i, w854558 (G s) X.τ (u i)) :
    w854558 (G^[4] s) X.τ (w927390 X.D u) := by
  obtain ⟨w571516, hR, -, -, -, -, -, hD, -⟩ := hL
  have h2 : 2 ≤ G s := le_trans (Nat.le_add_left 2 s) (hG.w188650 s)
  have hn1 : n ≤ G s := hn.trans (hG.v269580 s).le
  have hc : ∀ j i, w854558 (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using w828935 (y := X.τ) h2 1 (by norm_num)
    · simpa using w828935 (y := X.τ) h2 0 (by norm_num)
  have w197245 : ∀ j i, w854558 (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (w328027 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have w023342 : ∀ j i, w854558 (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (w571516 (w328027 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (w571516 (w328027 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (w197245 j i)
      (w968506 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : n ≤ G (G (G s)) := hn.trans (hG.w016201 3 s)
  exact (hR (w328027 X) (G (G (G s))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => w023342 a i)

end w595542

theorem w595542 : w309955 := by
  classical
  have mono := @w595542.w968506
  have mem_iff := @w595542.w162699
  intro G G' hGG' hL hC w482950 w905552 s n m N r X e t b w217862 he ht hm hb
  have hG : w439130.V.w618655.w767388 G := hGG'.1
  obtain ⟨w571516, hR, -⟩ := id hL
  have hn : n ≤ s := w217862.2.1
  have h2 : 2 ≤ G s := le_trans (Nat.le_add_left 2 s) (hG.w188650 s)
  obtain ⟨w848696, -, ht₀, w103991⟩ : ∃ O, w556954 n O ∧ w032380 O t ∧ ∀ u, ¬ X.Le O m b u := by
    unfold w523590.w611105 at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (w595542.w328027 X) (G s)
    (by show Fintype.card (Fin n) ≤ _; simpa using hn.trans (hG.v269580 s).le)
  obtain ⟨w196953, w617340, w383088⟩ : ∃ w196953 : Finset (Fin n → X.K),
      (∀ u, u ∈ w196953 ↔ ∀ i, w854558 (G s) X.τ (u i)) ∧ w196953.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.v049081 (i := 2) hcard (hn.trans (hG.w016201 2 s))
  have w925897 : ∀ i, w854558 (G s) X.τ (X.τ i) := fun i =>
    w595542.w161162 h2 i
  have w167149 : X.τ ∈ w196953 := (w617340 _).2 w925897
  obtain ⟨u₀, w407711, hmax⟩ := w196953.exists_max_image (fun u => w848696.valuation (w927390 X.D u))
    ⟨_, w167149⟩
  set J := w927390 X.D u₀ with w513829
  have w632629 : J ≠ 0 := by
    intro h0
    have h1 := hmax _ w167149
    rw [h0, map_zero] at h1
    exact w595542.w051402 X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : w854558 (G^[4] s) X.τ J :=
    w595542.w986272 hG hL X hn u₀ ((w617340 _).1 w407711)
  have hls : w854558 (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : v992012 (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (w951798 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((w951798 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (w951798 (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.w016201 4 s)) h1
    have h1 : v992012 (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (w951798 (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (w595542.w328027 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ w632629],
        by simp [pow_ne_zero _ w632629]⟩
    exact this
  let tt : Fin n → X.K := fun i => if X.τ i ∈ w848696 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ w196953} ⊕ (Fin n ⊕ Fin r) → X.K :=
    Sum.elim (fun u => w927390 X.D u.1 * J⁻¹) (Sum.elim tt t)
  let eqv := Fintype.equivFin ({u // u ∈ w196953} ⊕ (Fin n ⊕ Fin r))
  let w : Fin (Fintype.card ({u // u ∈ w196953} ⊕ (Fin n ⊕ Fin r))) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hcont : w032380 w848696 w := by
    refine ⟨ht₀.1, fun k => ?_⟩
    show wf (eqv.symm k) ∈ w848696
    rcases eqv.symm k with u | i | j
    · exact (mem_iff w848696 w632629).2 (hmax _ u.2)
    · show (if X.τ i ∈ w848696 then X.τ i else (X.τ i)⁻¹) ∈ w848696
      split_ifs with h
      · exact h
      · exact (w848696.mem_or_inv_mem (X.τ i)).resolve_left h
    · exact ht₀.2 j
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr (Sum.inl i))
    have ht' : tt i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ w848696
    · rwa [show tt i = X.τ i by simp only [tt, h, ↓reduceIte]] at ht'
    · rw [show tt i = (X.τ i)⁻¹ by simp only [tt, h, ↓reduceIte]] at ht'
      have := inv_mem ht'
      rwa [inv_inv] at this
  have hsize : X.w889322 (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_fin]
      have hnr : n + r ≤ G^[1] s := hG.v707039 (i := 0) hn ht.1
      exact hG.up (hG.v707039 (i := 3) w383088 (hG.up hnr (by norm_num))) (by norm_num)
    · show w854558 _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i | j
      · have h1 := w595542.w986272 hG hL X hn u.1 ((w617340 _).1 u.2)
        have h2' := (w571516 (w595542.w328027 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (w571516 (w595542.w328027 X) (G^[5] s) _ _
          (mono (hG.w324033 (by norm_num) le_rfl) h1) h2').2.1
      · have h2' := (w571516 (w595542.w328027 X) (G s) _ _ (w925897 i) (w925897 i)).2.2.2.1
        show w854558 _ X.τ (if X.τ i ∈ w848696 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.w324033 (i := 1) (by norm_num) le_rfl) (w925897 i)
        · exact mono (hG.w324033 (i := 2) (by norm_num) le_rfl) h2'
      · exact mono (hG.w016201 6 s) (ht.2 j)
  have w342058 : w678714 (G^[6] s) X.τ := by
    obtain ⟨k, hk, w', hw', w728969⟩ := w217862.2.2
    exact ⟨w217862.1, hn.trans (hG.w016201 6 s), k, hk.trans (hG.w016201 6 s), w',
      fun l => mono (hG.w016201 6 s) (hw' l), w728969⟩
  have hbl : b * (J ^ m)⁻¹ ∉ w848696 := fun h =>
    w103991 u₀ ((mem_iff w848696 (pow_ne_zero _ w632629)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', w740289, hcont', w393659⟩ :=
    ((w482950 (G^[6] s) n X w342058).2.2 _ w w848696 hsize).1 hgen hcont _ hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, w393659, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := w740289
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, w020241⟩
    have hct : w032380 O' t := ⟨hcont'.1, fun j => by
      obtain ⟨k, hk⟩ := hwf (Sum.inr (Sum.inr j))
      have := hcont'.2 k
      rw [hk] at this
      exact this⟩
    obtain ⟨u, hu, hle⟩ := w905552 s n m N r X e t w217862 he ht hm f hfe w020241 O' hct
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (w617340 _).2 hu.2⟩)
    have w775088 := hcont'.2 k
    rw [hk] at w775088
    have w149917 := (mem_iff O' w632629).1 w775088
    refine (mem_iff O' (pow_ne_zero _ w632629)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' w149917 m)

end w439130.w705092.Cone
