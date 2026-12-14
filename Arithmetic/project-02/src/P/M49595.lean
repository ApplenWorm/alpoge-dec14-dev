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


namespace w696286

theorem w101362 {K L τ : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (hφ : Function.Injective φ) {g : ℕ} {y : τ → K} {x : K}
    (h : w854558 g (φ ∘ y) (φ x)) : w854558 g y x := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨H, w152520, w954584, hφ ?_⟩
  have e : (fun o : Option τ => o.elim (φ x) (φ ∘ y)) =
      φ ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← hH, e]
  exact DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) (f := fun o : Option τ => o.elim x y) φ.toIntAlgHom) H

theorem w968506 {K τ : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K}
    {x : K} (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  exact ⟨H, w152520, (w951798 (Option τ) Empty g g' H 0).1 hg w954584, hH⟩

theorem w657288 {K σ : Type} [CommRing K] (z : σ → K) (r : K)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim r z) R =
      (optionEquivLeft ℤ σ R).eval₂ (aeval z).toRingHom r := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w770658 {K : Type} [CommRing K] {n b : ℕ} (z : Fin n → K)
    (W : Polynomial (MvPolynomial (Fin n) ℤ)) (hW : W.Monic) (hb : w596923 b W) (r : K)
    (hr : W.eval₂ (aeval z).toRingHom r = 0) : w854558 (2 * b + 1) z r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w299581⟩ :=
    w951798 (Fin n) Empty b b 0 0
  refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
  · simpa using hW.ne_zero
  · exact w299581 _ (by simpa using hb)
  · rw [w657288]; simpa using hr

theorem w731864 {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (z : Fin n → K)
    (l : Fin n) : w854558 2 z (z l) := by
  obtain ⟨-, -, h3, -, -, -, -⟩ := w951798 (Option (Fin n)) Empty 1 1 0 0
  obtain ⟨-, -, -, -, h5, -⟩ := w951798 (Option (Fin n)) Empty 1 1 (X (some l)) 0
  obtain ⟨-, -, -, -, -, w911673, -⟩ := w951798 (Option (Fin n)) Empty 1 1 (X none) (-X (some l))
  refine ⟨X none - X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]; intro h
    exact Option.some_ne_none l (MvPolynomial.X_injective h).symm
  · rw [sub_eq_add_neg]; exact w911673 (h3 _) (h5 (h3 _))
  · simp

theorem w344091 (m j : ℕ) :
    v992012 (j + m.choose j) (MvPolynomial.esymm (Fin m) ℤ j) := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := w951798 (Fin m) (Fin m) 1 0 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w263271, -⟩ :=
    w951798 (Fin m) (Finset (Fin m)) j 0 0 0
  have w728137 : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      v992012 j (∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) := by
    intro t ht
    have hc := (Finset.mem_powersetCard.mp ht).2
    simpa [hc] using (h13 t (fun i => X i) (fun i _ => h3 i)).2
  have := (w263271 _ (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) w728137).1
  simpa [MvPolynomial.esymm, Finset.card_powersetCard] using this

theorem w603147 (G : ℕ → ℕ) (w890316 : v074912.v801307 G) (EB : w198150) (p : Polynomial EB.K)
    (hp : p.Monic) (hsplit : p.roots.card = p.natDegree) (b M g2 : ℕ)
    (w432456 : ∀ r ∈ p.roots, w854558 b EB.y r) (w795580 : p.natDegree ≤ M) (hb : b ≤ g2)
    (hM : M + 2 ^ M ≤ g2) (k : ℕ) (hk : k ≤ p.natDegree) :
    w854558 (G g2) EB.y (p.coeff k) := by
  have w573381 := Polynomial.coeff_eq_esymm_roots_of_card hsplit hk
  rw [hp.leadingCoeff, one_mul] at w573381
  set j := p.natDegree - k with w882727
  have hj : j ≤ M := by omega
  set R := p.roots
  let v : Fin R.toList.length → EB.K := R.toList.get
  have hv' : R.esymm j = aeval v (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, List.ofFn_get,
      Multiset.coe_toList]
  have hlen : R.toList.length = p.natDegree := by rw [Multiset.length_toList, hsplit]
  have hvs : ∀ i, w854558 g2 EB.y (v i) := fun i =>
    w968506 hb (w432456 _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hB : v992012 g2 (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    have h1 := w344091 R.toList.length j
    have h2 := Nat.choose_le_two_pow R.toList.length j
    have h3 : 2 ^ R.toList.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (w951798 _ Empty _ g2 _ 0).1 (by omega) h1
  have hB1 : v992012 g2 (1 : MvPolynomial (Fin R.toList.length) ℤ) := by
    have := (w951798 (Fin R.toList.length) Empty g2 0 0 0).2.2.2.1 1
      (by simpa using Nat.one_le_two_pow)
    simpa using this
  refine (w890316 EB g2 (Fin R.toList.length)).1 v _ hvs ?_
  rcases neg_one_pow_eq_or EB.K j with h1 | h1
  · refine ⟨_, 1, hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, w573381, h1, one_mul, hv']
  · refine ⟨_, 1, (w951798 _ Empty g2 0 _ 0).2.2.2.2.1 hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, w573381, h1, neg_one_mul, hv', map_neg]

end w696286


theorem w696286 : w963404 := by
  intro w835597 G G' w922230 hL w319278 s n X Y ι hι hS
  obtain ⟨-, w890316, -⟩ := hL
  have w864562 := w922230.1
  obtain ⟨y, W, ⟨w939007, w395006, -, hgen⟩, w703229, -⟩ := w319278 s Y.K n Y.τ hS
  let f : X.K →ₐ[ℚ] Y.K := ι.toRatAlgHom
  have hfinj : Function.Injective f := ι.injective
  let L : IntermediateField ℚ Y.K := f.fieldRange
  have hfτ : ∀ l, f (X.τ l) = Y.τ l := fun l => congrFun hι l
  have w508940 : gen Y.τ ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨l, rfl⟩; exact ⟨X.τ l, hfτ l⟩)
  let w042989 := gen Y.τ
  let K : IntermediateField w042989 Y.K := IntermediateField.extendScalars w508940
  let w425015 : MvPolynomial (Fin n) ℤ →+* w042989 :=
    (aeval fun i => (⟨Y.τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : w042989)).toRingHom
  have w018247 : (algebraMap w042989 Y.K).comp w425015 = (aeval Y.τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [w425015]
    · intro i; simp [w425015]
  have hy0 : Polynomial.aeval y (W.map w425015) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, w018247]; exact w395006
  have hint : IsIntegral w042989 y := ⟨W.map w425015, w939007.map w425015, by rwa [Polynomial.aeval_def] at hy0⟩
  have hprim : IntermediateField.adjoin w042989 {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x; simp [Option.exists, eq_comm]
  have := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional w042989 Y.K :=
    LinearEquiv.finiteDimensional
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv).toLinearEquiv
  have w510431 := IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element w042989 hprim K
  have w427263 : IsIntegral K y := hint.tower_top
  set g := (minpoly K y).map (algebraMap K Y.K) with hg
  set M := (minpoly K y).natDegree with hM
  have w192123 : g.natDegree = M := by simp [g, M, Polynomial.natDegree_map]
  let c : Fin (M + 1) → Y.K := fun k => g.coeff k
  have w982931 : ∀ k, c k ∈ K := fun k => by simp [c, g, Polynomial.coeff_map]
  have hKc : IntermediateField.adjoin w042989 (Set.range c) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨k, rfl⟩; exact w982931 k
    · rw [← w510431]; apply IntermediateField.adjoin.mono
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
      have : k ≤ M := w192123 ▸ Polynomial.le_natDegree_of_mem_supp k hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hLc : L = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) := by
    rw [← IntermediateField.adjoin_adjoin_left, hKc]; rfl
  have hpre : ∀ k, ∃ x, f x = c k := fun k => w982931 k
  choose pre hpre using hpre
  let w : Fin (n + (M + 1)) → X.K := Fin.append X.τ pre
  let E := AlgebraicClosure Y.K
  let e : Y.K →+* E := algebraMap Y.K E
  let EB : w198150 := ⟨E, Fin n, e ∘ Y.τ, Y.basis.1.map' (f := e.toRatAlgHom) e.injective⟩
  let w265044 : Polynomial E := W.map (aeval (e ∘ Y.τ)).toRingHom
  have w445303 : w265044.Monic := w939007.map _
  have hdvd : g.map e ∣ w265044 := by
    have h1 : minpoly K y ∣ (W.map w425015).map (algebraMap w042989 K) :=
      (minpoly.dvd_map_of_isScalarTower w042989 K y).trans
        (Polynomial.map_dvd _ (minpoly.dvd w042989 y hy0))
    have h2 := Polynomial.map_dvd e (Polynomial.map_dvd (algebraMap K Y.K) h1)
    have h3 : ((((W.map w425015).map (algebraMap w042989 K)).map (algebraMap K Y.K)).map e) = w265044 := by
      simp only [Polynomial.map_map, w265044]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [w425015, e]
    rwa [h3] at h2
  have w090448 : (g.map e).Monic := ((minpoly.monic w427263).map _).map _
  have hsplit : (g.map e).roots.card = (g.map e).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have w549245 : (g.map e).natDegree = M := by rw [Polynomial.natDegree_map, w192123]
  have hle : (g.map e).roots ≤ w265044.roots := Polynomial.roots.le_of_dvd w445303.ne_zero hdvd
  have w625586 : M ≤ G s := by
    have a1 := Multiset.card_le_card hle
    have a2 := Polynomial.card_roots' w265044
    have a3 : w265044.natDegree ≤ W.natDegree := Polynomial.natDegree_map_le
    have w560602 := w703229.1
    omega
  have w432456 : ∀ r ∈ (g.map e).roots, w854558 (2 * G s + 1) EB.y r := by
    intro r hr
    have hr' : w265044.IsRoot r := (Polynomial.mem_roots w445303.ne_zero).mp (Multiset.mem_of_le hle hr)
    apply w696286.w770658 (e ∘ Y.τ) W w939007 w703229 r
    have := hr'.eq_zero
    rwa [Polynomial.eval_map] at this
  obtain ⟨w260135, hP2⟩ : ∃ w260135, 2 ^ G s = w260135 := ⟨_, rfl⟩
  obtain ⟨g2, w056976⟩ : ∃ g2, g2 = 2 * G s + 1 + w260135 := ⟨_, rfl⟩
  have hg2 : G g2 ≤ G' s := by
    have w747348 : G s ≤ G^[1] s := le_rfl
    have w583709 : 2 ≤ G^[1] s := by
      have := w864562.w188650 s; simp only [Function.iterate_one]; omega
    have w462446 : 2 * G s ≤ G^[2] s := w864562.v904578 w583709 w747348
    have w810668 : 1 ≤ G^[2] s := w864562.up (by omega : 1 ≤ G^[1] s) (by norm_num)
    have w623347 : 2 * G s + 1 ≤ G^[3] s := w864562.v707039 w462446 w810668
    have w355749 : w260135 ≤ G^[3] s := hP2 ▸ w864562.up (w864562.w089393 w747348) (by norm_num)
    have w331617 : g2 ≤ G^[4] s := w056976 ▸ w864562.v707039 w623347 w355749
    exact w922230.le (w864562.v073861 w331617) (by norm_num)
  have w639332 : ∀ k, w854558 (G' s) X.τ (pre k) := by
    intro k
    have hk : (k : ℕ) ≤ (g.map e).natDegree := by rw [w549245]; omega
    have w298825 : 2 ^ M ≤ w260135 := hP2 ▸ Nat.pow_le_pow_right (by norm_num) w625586
    have hE : w854558 (G g2) EB.y ((g.map e).coeff k) :=
      w696286.w603147 G w890316 EB _ w090448 hsplit (2 * G s + 1) M g2 w432456 w549245.le
        (by omega) (w056976 ▸ Nat.add_le_add (by omega) w298825) k hk
    rw [Polynomial.coeff_map] at hE
    have hY : w854558 (G g2) Y.τ (c k) := w696286.w101362 e e.injective hE
    rw [← hpre k, ← hι] at hY
    exact w696286.w968506 hg2
      (w696286.w101362 ι ι.injective hY)
  have hsG : s ≤ G s := (w864562.v269580 s).le
  have w633919 : 2 * G s + 1 ≤ G' s := le_trans (by omega) (le_trans (w864562.v269580 g2).le hg2)
  refine ⟨X.basis.1, by have := hS.2.1; omega, n + (M + 1), by have := hS.2.1; omega, w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun l => ?_) (fun k => ?_) i
    · have h2 := w864562.w188650 s
      simpa [w] using w696286.w968506 (g' := G' s) (by omega)
        (w696286.w731864 X.τ l)
    · simpa [w] using w639332 k
  · rw [eq_top_iff]; intro x _
    have hx : f x ∈ L := ⟨x, rfl⟩
    rw [hLc] at hx
    have hsub :
        IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) ≤ (gen w).map f := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨X.τ l,
          IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ l, by simp [w]⟩, hfτ l⟩
      · exact ⟨pre k,
          IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ k, by simp [w]⟩, hpre k⟩
    obtain ⟨z, hz, hzx⟩ := hsub hx
    rwa [← hfinj hzx]

end w439130.w705092.Cone
