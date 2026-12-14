import Mathlib
import P.M28223
import P.M38332
import P.M22590
import P.M09520
import P.M76050
import P.M83831
import P.M15397
import P.M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w849443.w136443

open MvPolynomial

noncomputable section

theorem w291312 {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let w674330 : Fin s := ⟨1, hs⟩
    have w254759 : w674330 ≠ i0 := by simp [i0, w674330, Fin.ext_iff]
    let w143137 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let w864767 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) w674330 0)
    have hcomp : w864767 = w864767.comp w143137 := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [w143137, w864767, Function.update_apply]
      · simp [w143137, w864767, Function.update_apply, hj]
    have hle : RingHom.ker w143137 ≤ RingHom.ker w864767 := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have w713276 : RingHom.ker w143137 ≠ RingHom.ker w864767 := by
      intro h
      have h2 : X w674330 ∈ RingHom.ker w864767 := by
        rw [RingHom.mem_ker]
        simp [w864767]
      rw [← h, RingHom.mem_ker] at h2
      simp [w143137, w254759] at h2
    have hbot : RingHom.ker w143137 ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker w143137 := by
        rw [RingHom.mem_ker]
        simp [w143137]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime w143137
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, w894379⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker w143137)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have w759951 : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at w894379
      exact hbot w894379.symm
    have := hQ.isMaximal_of_ne_bot w759951
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [w894379] at hm
    exact w713276 (hm.eq_of_le (RingHom.ker_isPrime w864767).ne_top hle)
  have w592256 := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at w592256
  rw [← w592256]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem w562822 {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem w187717 {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (w592256 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra w713276
    apply hcon P w713276
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← w562822]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [w099071.E.w913498.w542318] at h2
  have h3 := h2.trans w592256
  norm_num at h3

theorem w391360 {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have w157548 : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have w455385 : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have w795580 : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ w795580 H.divX rfl w157548 w455385
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem w007476 {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (w592256 : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := w187717 p w592256 v F
  obtain ⟨w, G, hw, hG⟩ := w391360 p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem w370234 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem w962441 : w211692.w849443.w825489 := by
  intro n k p hp v _ F hF
  have w592256 := w291312 p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := w007476 p hp.1 w592256 v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [w370234, Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem w985655 {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, w370234, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem w610274 (w364377 : w825489) {n k : ℕ} (p : Ideal (w840895 n k)) (hp : w228761 p) (F : w840895 n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial w099071.w340002, w ≠ 0 ∧
      ∀ P ∈ w245186 p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases w573381 : v ∈ w119097 p
  · obtain ⟨w, G, hw, hG⟩ := w364377 n k p hp v w573381 F hF
    refine ⟨w, hw, fun P hP w887421 => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [w985655, w887421, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : w099071.w340002, (MvPolynomial.X v - MvPolynomial.C a : w840895 n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact w573381 hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem w027498 (w : Polynomial w099071.w340002) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap w099071.w340002 ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap w099071.w340002 ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem w280285 (w : Polynomial w099071.w340002) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := w099071.E.w913498.w883398 w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem w260251 (w364377 : w825489) : w851296 := by
  intro n k p hp F hF
  choose w hw hwP using w610274 w364377 p hp F hF
  refine ⟨?_, fun P hP w887421 v => w280285 (w v) (hw v) _ (hwP v P hP w887421)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => w027498 (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem w298546 : w211692.w849443.w851296 := w260251 w962441

theorem w539984 (w364377 : w825489) : w839953 := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : w099071.w340002, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : w840895 n k) ∉ p := hi
  by_cases hc : ∃ a : w099071.w340002, algebraMap w099071.w340002 ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((w260251 w364377 n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ w245186 p, w029248 P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := w364377 n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial w099071.w340002) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap w099071.w340002 ℂ) (x i)),
        w099071.E.w913498.w151005 Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [w985655, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq w681560 using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact w681560 j P hP.1 hP.2

theorem w840876 : w211692.w849443.w839953 := w539984 w962441

theorem w853122 {n k : ℕ} (p : Ideal (w840895 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ w172572 p) :
    ∃ x ∈ w099071.w227577 (w043532 p), ∀ i : Fin n, algebraMap w099071.w340002 ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem w315967 : w211692.w849443.w988419 := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, w713276⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := w853122 p P hP
    exact ⟨x, hx, by rw [hxP]; exact w713276⟩
  · obtain ⟨P, hP, w713276⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := w853122 p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact w713276⟩

theorem w169828 : w211692.w849443.w297955 := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : w099071.w340002,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : w840895 n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ w172572 p, ∀ i, P (Sum.inl i) = algebraMap w099071.w340002 ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap w099071.w340002 ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ w245186 p, ∀ i, P (Sum.inl i) = algebraMap w099071.w340002 ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold w099071.w895908 at hc1
  split_ifs at hc1 with hii
  · rw [show w029248 P i = algebraMap w099071.w340002 ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', w713276⟩ := hp.1 i _ hc1
    exact w713276 (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show w029248 P i = algebraMap w099071.w340002 ℂ (a i) from hG P hP i,
      show w029248 P i' = algebraMap w099071.w340002 ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', w713276⟩ := hp.2.1 i i' N hii
    apply w713276
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem w886332 : w211692.w849443.w901002 := by
  intro w323015 hcon hns w102701 w423081 hconst A B hA hU n k p hp w658424
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ w119097 p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := w323015 A B hA hU w099071.w340002 n (w043532 p) hprime hdim (hns n k p w658424)
    refine (hfin.biUnion (t := fun x => {P | P ∈ w245186 p ∧ w029248 P = x})
      (fun x _ => w423081 n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨w161318, w674330, w315631, w399631, w854862, w713276, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨w029248 P, ⟨w102701 n k p P w161318, w674330, w315631, w399631, w854862, w713276, h1, h2⟩, w161318, rfl⟩
  · push Not at hi
    rw [hconst n k p w658424 hi]
    exact Set.finite_empty

theorem w687375 {σ : Type} (Q : Ideal (MvPolynomial σ w099071.w340002)) (hQ : Q.IsPrime)
    (a : σ → w099071.w340002) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ w099071.w340002, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra w713276
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 w713276).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem w201670 {n k : ℕ} (p : Ideal (w840895 n k)) (hp : w228761 p)
    (Q : Ideal (MvPolynomial (Fin n) w099071.w340002)) (hQ : Q.IsPrime) (hle : w043532 p ≤ Q)
    (f : MvPolynomial (Fin n) w099071.w340002) (w606310 : f ∈ Q) (hfp : f ∉ w043532 p) : Q.IsMaximal := by
  have w133169 := w291312 p hp.1 hp.2.1.le
  have hpX := w448410 p hp
  have w988217 : Algebra.trdeg w099071.w340002 (MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := w099071.w340002) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) w133169
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : w099071.w340002, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := w007476 (w043532 p) hpX w988217 i f hfp
    have w823039 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) w099071.w340002) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap w099071.w340002 (MvPolynomial (Fin n) w099071.w340002))
          (MvPolynomial.X i)) f) w606310
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at w823039
    rcases hQ.mem_or_mem w823039 with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, w071167⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using w071167
  choose a ha using hx
  exact w687375 Q hQ a ha

theorem w129093 {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have w860464 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at w860464
      exact ENat.top_ne_one w860464.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem w634697 : w211692.w849443.w734269 := by
  intro n k p hp hex
  obtain ⟨i0, w802658⟩ := hex
  have w069362 : ∀ a : w099071.w340002, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : w840895 n k) ∉ p := w802658
  have hpX := w448410 p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p) := Ideal.Quotient.isDomain _
  have w399561 : Ring.KrullDimLE 1 (MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (w043532 p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, w333658⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have w606310 : f ∈ Q := hzI
    have hfp : f ∉ w043532 p := fun h => w333658 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have w901777 : w043532 p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have w544475 := w201670 p hp Q hQp w901777 f w606310 hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (w043532 p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact w901777
    have w428092 := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (w043532 p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at w428092
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p) := by
    intro h0
    have w291879 := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p)
    have hmax : (w043532 p).IsMaximal := Ideal.Quotient.maximal_of_isField _ w291879
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := w099071.w340002)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ w043532 p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact w069362 (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 w399561
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact w129093 h1 h0

theorem w503538 : w211692.w849443.w633081 := fun _ => w634697

theorem w810830 : w211692.w902096 :=
  w886332 w099071.Top.w643690 w634697 w315967 w211692.w849443.w100923
    w840876 w169828

end

end w211692.w849443.w136443
