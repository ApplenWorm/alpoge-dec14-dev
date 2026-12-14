import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w830916

theorem w968506 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (w951798 (Option ι) PUnit g g' H H).1 h hB, hz⟩

abbrev w328027 {d : ℕ} (X : w931289 d) : w198150 where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem w804391 {d s : ℕ} (X : w931289 d) (hy : X.w889322 s X.y) : X.n ≤ s := by
  have hinj : Function.Injective X.T := X.basis.1.injective.of_comp
  have := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem w051402 {d : ℕ} (X : w931289 d) : w927390 X.D X.τ ≠ 0 := by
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

theorem w986272 (hG : w767388 G) (hL : v074912.v602443 G) {d s : ℕ} (X : w931289 d)
    (hy : X.w889322 s X.y) (u : Fin X.n → X.K) (hu : ∀ i, w854558 (G s) X.τ (u i)) :
    w854558 (G^[4] s) X.τ (w927390 X.D u) := by
  obtain ⟨w571516, hR, -, -, -, -, -, hD, -⟩ := hL
  have hn : X.n ≤ s := w804391 X hy
  have hn1 : X.n ≤ G s := hn.trans (hG.v269580 s).le
  have hc : ∀ j i, w854558 (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    have hk := (w571516 (w328027 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using hk 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hk 0 (by simp)
  have w197245 : ∀ j i, w854558 (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (w328027 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin X.n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin X.n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have w023342 : ∀ j i, w854558 (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (w571516 (w328027 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (w571516 (w328027 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (w197245 j i)
      (w968506 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : X.n ≤ G (G (G s)) := hn.trans (hG.w016201 3 s)
  exact (hR (w328027 X) (G (G (G s))) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => w023342 a i)

end w830916

theorem w830916 : w670883 := by
  classical
  have mono := @w830916.w968506
  have mem_iff := @w830916.w162699
  intro G G' hGG' hL hC w045178 w755951 s d m N X e b hy he hm hb
  have hG : w767388 G := hGG'.1
  have hL' := hL
  obtain ⟨w571516, hR, -⟩ := hL'
  have hn : X.n ≤ s := w830916.w804391 X hy
  obtain ⟨w848696, w474133, w103991⟩ : ∃ O, w556954 X.n O ∧ ∀ u, ¬ X.Le O m b u := by
    unfold w931289.w611105 at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (w830916.w328027 X) (G s)
    (by show Fintype.card (Fin X.n) ≤ _; simpa using hn.trans (hG.v269580 s).le)
  obtain ⟨w196953, w617340, w383088⟩ : ∃ w196953 : Finset (Fin X.n → X.K),
      (∀ u, u ∈ w196953 ↔ ∀ i, w854558 (G s) X.τ (u i)) ∧ w196953.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.v049081 (i := 2) hcard (hn.trans (hG.w016201 2 s))
  have hy0 := w571516 (w830916.w328027 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)
  have w925897 : ∀ i, w854558 (G s) X.τ (X.τ i) := fun i => hy0.2.2.2.2.1 i
  have w167149 : X.τ ∈ w196953 := (w617340 _).2 w925897
  obtain ⟨u₀, w407711, hmax⟩ := w196953.exists_max_image (fun u => w848696.valuation (w927390 X.D u))
    ⟨_, w167149⟩
  set J := w927390 X.D u₀ with w513829
  have w632629 : J ≠ 0 := by
    intro h0
    have h1 := hmax _ w167149
    rw [h0, map_zero] at h1
    exact w830916.w051402 X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : w854558 (G^[4] s) X.τ J :=
    w830916.w986272 hG hL X hy u₀ ((w617340 _).1 w407711)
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
    have := (hR (w830916.w328027 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ w632629],
        by simp [pow_ne_zero _ w632629]⟩
    exact this
  let t : Fin X.n → X.K := fun i => if X.τ i ∈ w848696 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ w196953} ⊕ Fin X.n → X.K := Sum.elim (fun u => w927390 X.D u.1 * J⁻¹) t
  let eqv := Fintype.equivFin ({u // u ∈ w196953} ⊕ Fin X.n)
  let w : Fin (Fintype.card ({u // u ∈ w196953} ⊕ Fin X.n)) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hQ : ∀ q : ℚ, (q : X.K) ∈ w848696 := fun q => by simpa using w474133.1 q
  have hcont : w032380 w848696 w := by
    refine ⟨hQ, fun k => ?_⟩
    show wf (eqv.symm k) ∈ w848696
    rcases eqv.symm k with u | i
    · exact (mem_iff w848696 w632629).2 (hmax _ u.2)
    · show (if X.τ i ∈ w848696 then X.τ i else (X.τ i)⁻¹) ∈ w848696
      split_ifs with h
      · exact h
      · exact (w848696.mem_or_inv_mem (X.τ i)).resolve_left h
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr i)
    have ht : t i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ w848696
    · rwa [show t i = X.τ i by simp only [t, h, ↓reduceIte]] at ht
    · rw [show t i = (X.τ i)⁻¹ by simp only [t, h, ↓reduceIte]] at ht
      have := inv_mem ht
      rwa [inv_inv] at this
  have hsize : X.w889322 (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      exact hG.up (hG.v707039 (hG.up w383088 (by norm_num)) (hn.trans (hG.w016201 3 s)))
        (by norm_num)
    · show w854558 _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i
      · have h1 := w830916.w986272 hG hL X hy u.1 ((w617340 _).1 u.2)
        have h2 := (w571516 (w830916.w328027 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (w571516 (w830916.w328027 X) (G^[5] s) _ _
          (mono (hG.w324033 (by norm_num) le_rfl) h1) h2).2.1
      · have h2 := (w571516 (w830916.w328027 X) (G s) _ _ (w925897 i) (w925897 i)).2.2.2.1
        show w854558 _ X.τ (if X.τ i ∈ w848696 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.w324033 (i := 1) (by norm_num) le_rfl) (w925897 i)
        · exact mono (hG.w324033 (i := 2) (by norm_num) le_rfl) h2
  have w336925 : X.w889322 (G^[6] s) X.y :=
    ⟨hy.1.trans (hG.w016201 6 s), fun i => mono (hG.w016201 6 s) (hy.2 i)⟩
  have hbl : b * (J ^ m)⁻¹ ∉ w848696 := fun h =>
    w103991 u₀ ((mem_iff w848696 (pow_ne_zero _ w632629)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', w740289, hcont', w393659⟩ := w755951 (G^[6] s) d _ X w _ w848696 w336925 hsize hgen hcont hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, w393659, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := w740289
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, w020241⟩
    obtain ⟨u, hu, hle⟩ := w045178 s d m N X e hy he hm f hfe w020241 O' hcont'.1
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (w617340 _).2 hu.2⟩)
    have w775088 := hcont'.2 k
    rw [hk] at w775088
    have w149917 := (mem_iff O' w632629).1 w775088
    refine (mem_iff O' (pow_ne_zero _ w632629)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' w149917 m)

end w439130.w705092.w374723
