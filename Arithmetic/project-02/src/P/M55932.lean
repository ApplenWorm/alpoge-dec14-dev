import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

private theorem w347257 (cl : w325526) (hD : w229904) {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (Y : Frame k F) (R : w877358 k F) {t : F} (ht : Y.D t = 1) (h : R.v121985 t ≠ 0) : Y.K R = R.v121985 t - 1 := by
  have hz := R.w768506 cl.w477299
  obtain ⟨h0, hK⟩ := Y.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 R hz
  have := (((hD k F Y R _ hz).1 0 _ (w004236 ((Y.D R.v901826)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.v976526 cl.w633397]) t h).2
  rw [hK, ← R.w926864 cl.w633397 h0, ← this]
  simp [ht]

open IntermediateField in
theorem w144445 : w031135 := by
  intro cl hK hD k F _ _ _ hc X hg P Q hPQ
  have := hc.w734117
  obtain ⟨E, hE⟩ : ∃ E : v211053 k F, E = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have deg : E.v957260 = 2 := by rw [hE, w763942, w221478, w221478]; rfl
  have w188036 : E P = 1 := by simp [hE, hPQ]
  have w137746 : E Q = 1 := by simp [hE, hPQ]
  have w316332 : ∀ R, R ≠ P → R ≠ Q → E R = 0 := fun R h h' => by simp [hE, h, h']
  have e0 : ∀ R, 0 ≤ E R := fun R => by
    simp only [hE, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨-, -, -, -, hex, hsum, -⟩ := (hK k F X).2 E
  obtain ⟨f, hf, w029106, w568150⟩ := hex (by rw [hg, deg]; norm_num) P
  replace w568150 : P.v121985 f = -1 := by omega
  have low : ∀ R, -E R ≤ R.v121985 f := fun R => (R.w428718 w029106).1 ((cl.w335429 k F E f).1 hf R)
  have w597550 : ∀ c, f ≠ algebraMap k F c := fun c h => by
    have := cl.w041664 k F P c (by rintro rfl; exact w029106 (by simpa using h))
    rw [← h] at this
    omega
  have w268104 : Q.v121985 f = -1 := by
    by_contra h
    have h1 : (1 : F) ∈ w169090 k (Finsupp.single P 1 : v211053 k F) := (cl.w335429 k F _ _).2 fun R => Or.inr (by
      rw [R.v976526 cl.w633397, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have h2 : f ∈ w169090 k (Finsupp.single P 1 : v211053 k F) := (cl.w335429 k F _ _).2 fun R => Or.inr (by
      have := low R
      by_cases hR : R = P
      · simp [hR, w568150]
      · rw [Finsupp.single_eq_of_ne hR]
        by_cases hR' : R = Q
        · subst hR'
          omega
        · rwa [w316332 R hR hR'] at this)
    have h3 := cl.w556807 k F (Finsupp.single P 1) (by rw [hg, w221478]; norm_num)
    rw [hg, w221478] at h3
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h1⟩ : w169090 k (Finsupp.single P 1 : v211053 k F))
      (by simp)).1 (by omega) ⟨f, h2⟩
    exact w597550 c (by rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm)
  obtain ⟨fin, w795580⟩ := cl.w438562 k F f w597550
  have two : finrank k⟮f⟯ F = 2 := by
    have mem : ∀ R, R.v121985 f = -1 → R ∈ (v964276 k f).support := fun R h => by
      rw [Finsupp.mem_support_iff, v432712 cl.w907986 w029106]
      omega
    rw [v211053.w438562, Finsupp.sum, Finset.sum_eq_add_of_mem P Q (mem P w568150) (mem Q w268104) hPQ fun R _ h => by
      have := low R
      rw [w316332 R h.1 h.2] at this
      rw [v432712 cl.w907986 w029106]
      omega, v432712 cl.w907986 w029106, v432712 cl.w907986 w029106, w568150, w268104] at w795580
    omega
  have : Algebra.IsQuadraticExtension k⟮f⟯ F := ⟨two⟩
  have := (cl.w603287 k F k⟮f⟯ fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h ▸ mem_adjoin_simple_self k f)
    exact w597550 c hc.symm).1
  have : Nontrivial (F ≃ₐ[k⟮f⟯] F) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, two]
    norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : F ≃ₐ[k⟮f⟯] F)
  have σf : σ f = f := σ.commutes (AdjoinSimple.gen k f)
  have w390176 : ∀ c, σ (algebraMap k F c) = algebraMap k F c := (σ.restrictScalars k).commutes
  have tr : ∀ (R : w877358 k F) g, (R.v412612 (w205338.v438354 σ)).v121985 (σ g) = R.v121985 g := fun R g =>
    (cl.w716734 k F F (w205338.v438354 σ) R g).1
  have hQ : Q.v412612 (w205338.v438354 σ) = P := by
    by_contra h
    by_cases h' : Q.v412612 (w205338.v438354 σ) = Q
    · exact hσ ((cl.inertia k k⟮f⟯ F Q f⁻¹ (by rw [Q.w926864 cl.w633397 w029106, w268104]; rfl)).2 σ 1 h'
        (w086525 (by ext; rfl)) (by simp [σf]))
    · have h1 := low (Q.v412612 (w205338.v438354 σ))
      have h2 := tr Q f
      rw [w316332 _ h h'] at h1
      rw [σf] at h2
      omega
  obtain ⟨D, hD1⟩ := cl.w348956 k F f w597550
  let Y : Frame k F := ⟨f, D, hD1⟩
  have w117922 := w347257 cl hD Y P hD1 (by omega)
  have w634411 := w347257 cl hD Y Q hD1 (by omega)
  have shift : ∀ c, f - algebraMap k F c ∈ w169090 k E := fun c => Submodule.sub_mem _ hf
    ((cl.w335429 k F _ _).2 fun R => R.w826404 (by have := e0 R; omega) (R.w133803 cl.w041664 c))
  have key : ∀ R ∈ (Y.K.support.erase P).erase Q, Y.K R = 1 ∧ R.v121985 (f - algebraMap k F (R.val f)) = 2 := by
    intro R hR
    simp only [Finset.mem_erase, Finsupp.mem_support_iff] at hR
    have h0 := low R
    rw [w316332 R hR.2.1 hR.1] at h0
    have h1 := (R.w428718 (sub_ne_zero.2 (w597550 _))).1 (R.w424189 cl (Or.inr h0))
    have h2 := w347257 cl hD Y R (t := f - algebraMap k F (R.val f)) (by simp [Y, hD1]) (by omega)
    have h3 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (w597550 _)) {R}
    rw [Finset.sum_singleton, w316332 R hR.2.1 hR.1] at h3
    omega
  refine ⟨σ.restrictScalars k, fun g => hQ ▸ tr Q g, (Y.K.support.erase P).erase Q, ?_, fun R hR g => ?_⟩
  · have h := cl.w350606 k F Y
    rw [hg, v211053.v957260, Finsupp.sum, ← Finset.add_sum_erase _ _ (a := P) (Finsupp.mem_support_iff.2 (by omega)),
      ← Finset.add_sum_erase _ _ (a := Q) (Finset.mem_erase.2 ⟨hPQ.symm, Finsupp.mem_support_iff.2 (by omega)⟩),
      Finset.sum_congr rfl fun R hR => (key R hR).1, Finset.sum_const, nsmul_one] at h
    omega
  · have : R.v412612 (w205338.v438354 σ) = R := by
      by_contra h
      have h1 := tr R (f - algebraMap k F (R.val f))
      have h2 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (w597550 _)) {R.v412612 (w205338.v438354 σ), R}
      rw [map_sub, σf, w390176] at h1
      rw [Finset.sum_pair h, h1, (key R hR).2] at h2
      have := e0 R
      have := e0 (R.v412612 (w205338.v438354 σ))
      omega
    have h := tr R g
    rwa [this] at h

end w439130.w902588.v878938
