import P.M91589

noncomputable section

open Set Topology Polynomial

namespace w439130.w705092.v746865

open w439130.w772194 (v506607 v748001 w744866 w492717 w021680 w379750)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

private def w288685 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  eval₂RingHom (MvPolynomial.aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

private lemma w946182 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    w492717 ξ t S = w288685 ξ t S := rfl

private lemma w708173 (ξ : Fin n → K) (t : K) (c : MvPolynomial (Fin n) k) :
    w288685 ξ t (C c) = MvPolynomial.aeval ξ c := by
  simp [w288685]

variable [Algebra k ℂ]

private def w435582 (p : v506607 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

private lemma w762074 (p : v506607 n × ℂ) (c : MvPolynomial (Fin n) k) :
    w435582 p (C c) = MvPolynomial.eval p.1 (MvPolynomial.map (algebraMap k ℂ) c) := by
  simp [w435582, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma w106802 (S : Polynomial (MvPolynomial (Fin n) k)) (p : v506607 n × ℂ) :
    w021680 (w379750 S) p = w435582 p S := by
  simp only [w021680, w379750, w435582, coe_eval₂RingHom, eval₂_map]
  refine congrArg (fun f => eval₂ f p.2 S) (RingHom.ext fun c => ?_)
  simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma w827367 (T : Polynomial (MvPolynomial (Fin n) ℂ)) : Continuous (w021680 T) := by
  unfold w021680
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma w709235 (S : Polynomial (MvPolynomial (Fin n) k)) :
    Continuous fun p : v506607 n × ℂ => w435582 p S := by
  exact (w827367 (w379750 S)).congr fun p => w106802 S p

section Points

variable {R : Subalgebra k K}

private def w703009.v600408 (φ : w703009 R) : R →ₐ[k] ℂ := φ

private lemma w703009.w557432 (φ : w703009 R) {s : K} (h : s ∈ R) : φ.val s = φ.v600408 ⟨s, h⟩ := by
  simp only [w703009.val, h, ↓reduceDIte]
  rfl

private lemma w703009.w008794 (φ : w703009 R) {s : K} (h : s ∉ R) : φ.val s = 0 := by
  simp only [w703009.val, h, ↓reduceDIte]

private lemma w703009.v854966 (φ : w703009 R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s + s') = φ.val s + φ.val s' := by
  rw [φ.w557432 hs, φ.w557432 hs', φ.w557432 (add_mem hs hs'), ← map_add]
  rfl

private lemma w703009.v939105 (φ : w703009 R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s * s') = φ.val s * φ.val s' := by
  rw [φ.w557432 hs, φ.w557432 hs', φ.w557432 (mul_mem hs hs'), ← map_mul]
  rfl

private lemma w703009.v855644 (φ : w703009 R) {s : K} (hs : s ∈ R) (m : ℕ) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [φ.w557432 hs, φ.w557432 (pow_mem hs m), ← map_pow]
  rfl

private lemma w703009.v204003 (φ : w703009 R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [φ.w557432 (R.algebraMap_mem c), ← φ.v600408.commutes c]
  rfl

private lemma w703009.v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  simpa using φ.v204003 1

private lemma w703009.v767216 (φ : w703009 R) : φ.val (0 : K) = 0 := by
  simpa using φ.v204003 0

omit [Algebra k ℂ] in
private lemma w713358 {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ c ∈ R := by
  have h : MvPolynomial.aeval ξ c ∈ Algebra.adjoin k (range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩
  exact Algebra.adjoin_le (range_subset_iff.2 hξ) h

private lemma w703009.w921950 (φ : w703009 R) {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    φ.val (MvPolynomial.aeval ξ c) = MvPolynomial.aeval (φ.v821038 ξ) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using φ.v204003 a
  | add p q hp hq => rw [map_add, φ.v854966 (w713358 hξ p) (w713358 hξ q), hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, φ.v939105 (w713358 hξ p) (w713358 hξ _), hp, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

omit [Algebra k ℂ] in
private lemma w786272 {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : w288685 ξ t S ∈ R := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a =>
    simp only [w288685, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mul_mem (w713358 hξ a) (pow_mem ht m)

private lemma w703009.w795130 (φ : w703009 R) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : φ.val (w288685 ξ t S) = w435582 (φ.v821038 ξ, φ.val t) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, φ.v854966 (w786272 hξ ht p) (w786272 hξ ht q), hp, hq, map_add]
  | monomial m a =>
    simp only [w288685, w435582, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [φ.v939105 (w713358 hξ a) (pow_mem ht m), φ.v855644 ht, φ.w921950 hξ]

end Points

section Cover

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}

omit [Algebra k ℂ] in
private lemma w652504 (i : Fin n) : ξ i ∈ w894713 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))

omit [Algebra k ℂ] in
private lemma w571199 : t ∈ w894713 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)

omit [Algebra k ℂ] in
private lemma w687975 : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ w894713 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))

variable {Z : v748001 n}

private lemma w765690 (w512847 : w744866 ξ t Δ Z) : MvPolynomial.aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, w441061⟩, -⟩ := w512847
  intro h0
  have hdvd : P ∣ C Δ := (w441061 _).1 (by rw [w946182, w708173, h0])
  have h1 : Z.eqn ∣ C Z.w739387 := by
    rw [hP, hdisc, ← Polynomial.map_C]
    exact Polynomial.map_dvd _ hdvd
  have h2 := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 Z.w176771)
  rw [Polynomial.natDegree_C] at h2
  exact absurd Z.degree_pos (by omega)

private lemma w422869 (w512847 : w744866 ξ t Δ Z) {s : K} (hs : s ∈ w894713 ξ t Δ) :
    ∃ r : ℕ × Polynomial (MvPolynomial (Fin n) k), w288685 ξ t r.2 = MvPolynomial.aeval ξ Δ ^ r.1 * s := by
  have hδ := w765690 w512847
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨(0, X), by simp [w288685]⟩
    · exact ⟨(1, 1), by simp [hδ]⟩
    · exact ⟨(0, C (MvPolynomial.X i)), by simp [w288685]⟩
  | algebraMap c => exact ⟨(0, C (MvPolynomial.C c)), by simp [w288685]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', C Δ ^ e' * S + C Δ ^ e * S'), ?_⟩
    simp only [map_add, map_mul, map_pow, w708173] at hS hS' ⊢
    rw [hS, hS']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', S * S'), ?_⟩
    simp only [map_mul] at hS hS' ⊢
    rw [hS, hS']
    ring

private lemma w848775 (w512847 : w744866 ξ t Δ Z) {s : K} (hs : s ∈ w894713 ξ t Δ) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ S : Polynomial (MvPolynomial (Fin n) k),
      w492717 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s := by
  obtain ⟨⟨e₀, S⟩, hS⟩ := w422869 w512847 hs
  refine Filter.eventually_atTop.2 ⟨e₀, fun e he => ⟨C Δ ^ (e - e₀) * S, ?_⟩⟩
  rw [w946182, map_mul, map_pow, w708173, hS, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

end Cover

section Lift

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : v748001 n}

open Classical in
private def w193424 (w512847 : w744866 ξ t Δ Z) (q : v506607 n × ℂ) (s : K) : ℂ :=
  if h : s ∈ w894713 ξ t Δ then
    w435582 q (Classical.choose (w422869 w512847 h)).2 / w435582 q (C Δ) ^ (Classical.choose (w422869 w512847 h)).1
  else 0

omit [Algebra k ℂ] in
private lemma w854908 {s : K} {e e' : ℕ} {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (h : w288685 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) (h' : w288685 ξ t S' = MvPolynomial.aeval ξ Δ ^ e' * s) :
    w288685 ξ t (S * C Δ ^ e' - S' * C Δ ^ e) = 0 := by
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, w708173, h, h']
  ring

private lemma w931599 (w512847 : w744866 ξ t Δ Z) {q : v506607 n × ℂ}
    (w441061 : ∀ S : Polynomial (MvPolynomial (Fin n) k), w288685 ξ t S = 0 → w435582 q S = 0) (hd : w435582 q (C Δ) ≠ 0) {s : K}
    (hs : s ∈ w894713 ξ t Δ) {e : ℕ} {S : Polynomial (MvPolynomial (Fin n) k)}
    (h : w288685 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) :
    w193424 w512847 q s = w435582 q S / w435582 q (C Δ) ^ e := by
  have hc := Classical.choose_spec (w422869 w512847 hs)
  simp only [w193424, hs, ↓reduceDIte]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), ← sub_eq_zero]
  have := w441061 _ (w854908 hc h)
  rwa [map_sub, map_mul, map_mul, map_pow, map_pow] at this

private def w795208 (w512847 : w744866 ξ t Δ Z) (q : v506607 n × ℂ)
    (w441061 : ∀ S : Polynomial (MvPolynomial (Fin n) k), w288685 ξ t S = 0 → w435582 q S = 0) (hd : w435582 q (C Δ) ≠ 0) :
    w894713 ξ t Δ →ₐ[k] ℂ where
  toFun r := w193424 w512847 q r
  map_one' := by
    rw [w931599 w512847 w441061 hd (1 : w894713 ξ t Δ).2 (e := 0) (S := 1) (by simp)]
    simp
  map_mul' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := w422869 w512847 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := w422869 w512847 r'.2
    rw [w931599 w512847 w441061 hd r.2 h, w931599 w512847 w441061 hd r'.2 h',
      w931599 w512847 w441061 hd (r * r').2 (e := e + e') (S := S * S')
        (by simp only [map_mul, Subalgebra.coe_mul, h, h']; ring)]
    rw [map_mul, pow_add, mul_div_mul_comm]
  map_zero' := by
    rw [w931599 w512847 w441061 hd (0 : w894713 ξ t Δ).2 (e := 0) (S := 0) (by simp)]
    simp
  map_add' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := w422869 w512847 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := w422869 w512847 r'.2
    rw [w931599 w512847 w441061 hd r.2 h, w931599 w512847 w441061 hd r'.2 h',
      w931599 w512847 w441061 hd (r + r').2 (e := e + e') (S := C Δ ^ e' * S + C Δ ^ e * S')
        (by simp only [map_add, map_mul, map_pow, w708173, Subalgebra.coe_add, h, h']; ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    field_simp
    ring
  commutes' c := by
    rw [w931599 w512847 w441061 hd (algebraMap k (w894713 ξ t Δ) c).2 (e := 0) (S := C (MvPolynomial.C c))
      (by simp [w288685])]
    simp [w435582]

end Lift

section Embedding

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : v748001 n}

private lemma w703009.w792210 (φ : w703009 (w894713 ξ t Δ)) (S : Polynomial (MvPolynomial (Fin n) k)) :
    φ.val (w288685 ξ t S) = w435582 (φ.v821038 ξ, φ.val t) S :=
  φ.w795130 w652504 w571199 S

private lemma w703009.w100042 (φ : w703009 (w894713 ξ t Δ)) :
    φ.val (MvPolynomial.aeval ξ Δ) = w435582 (φ.v821038 ξ, φ.val t) (C Δ) := by
  rw [← φ.w792210, w708173]

private lemma w703009.w344247 (w512847 : w744866 ξ t Δ Z) (φ : w703009 (w894713 ξ t Δ)) :
    w435582 (φ.v821038 ξ, φ.val t) (C Δ) ≠ 0 := by
  have hm : MvPolynomial.aeval ξ Δ ∈ w894713 ξ t Δ := w713358 w652504 Δ
  have h := φ.v939105 hm w687975
  rw [mul_inv_cancel₀ (w765690 w512847), φ.v511997, φ.w100042] at h
  exact left_ne_zero_of_mul_eq_one h.symm

private lemma w703009.w458318 (φ : w703009 (w894713 ξ t Δ)) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : w288685 ξ t S = 0) : w435582 (φ.v821038 ξ, φ.val t) S = 0 := by
  rw [← φ.w792210, hS, φ.v767216]

private lemma w703009.w188556 (w512847 : w744866 ξ t Δ Z) (φ : w703009 (w894713 ξ t Δ)) (s : K) :
    φ.val s = w193424 w512847 (φ.v821038 ξ, φ.val t) s := by
  by_cases hs : s ∈ w894713 ξ t Δ
  · obtain ⟨⟨e, S⟩, h⟩ := w422869 w512847 hs
    have hd := φ.w344247 w512847
    rw [w931599 w512847 (fun _ => φ.w458318) hd hs h, eq_div_iff (pow_ne_zero _ hd)]
    have h' := congrArg φ.val h
    rw [φ.w792210, φ.v939105 (pow_mem (w713358 w652504 Δ) _) hs,
      φ.v855644 (w713358 w652504 Δ), φ.w100042] at h'
    rw [h', mul_comm]
  · simp [w193424, hs, φ.w008794 hs]

private lemma w931486 (w512847 : w744866 ξ t Δ Z) :
    IsEmbedding fun φ : w703009 (w894713 ξ t Δ) => (φ.v821038 ξ, φ.val t) := by
  let D : Set (v506607 n × ℂ) := {q | w435582 q (C Δ) ≠ 0}
  let F : w703009 (w894713 ξ t Δ) → D := fun φ => ⟨(φ.v821038 ξ, φ.val t), φ.w344247 w512847⟩
  let H : D → K → ℂ := fun q s => w193424 w512847 q.1 s
  have hG : (fun φ : w703009 (w894713 ξ t Δ) => fun s => φ.val s) = H ∘ F :=
    funext fun φ => funext fun s => φ.w188556 w512847 s
  have hind : IsInducing fun φ : w703009 (w894713 ξ t Δ) => fun s => φ.val s := ⟨rfl⟩
  have hF : Continuous F := Continuous.subtype_mk
    ((continuous_pi fun i => (continuous_apply (ξ i)).comp hind.continuous).prodMk
      ((continuous_apply t).comp hind.continuous)) _
  have hH : Continuous H := continuous_pi fun s => by
    by_cases h : s ∈ w894713 ξ t Δ
    · simp only [H, w193424, h, ↓reduceDIte]
      exact ((w709235 _).comp continuous_subtype_val).div
        (((w709235 _).comp continuous_subtype_val).pow _) fun q => pow_ne_zero _ q.2
    · simp only [H, w193424, h, ↓reduceDIte]
      exact continuous_const
  refine ⟨IsInducing.subtypeVal.comp (IsInducing.of_comp hF hH (hG ▸ hind)), fun φ φ' h => ?_⟩
  have w573381 : ∀ s, φ.val s = φ'.val s := fun s => by
    have := congrFun (congrArg H (Subtype.ext h : F φ = F φ')) s
    rwa [← Function.comp_apply (f := H), ← hG, ← Function.comp_apply (f := H) (g := F), ← hG] at this
  exact AlgHom.ext fun r => by
    have := w573381 r
    rwa [φ.w557432 r.2, φ'.w557432 r.2] at this

end Embedding

section Range

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : v748001 n}

private lemma w378920 (w512847 : w744866 ξ t Δ Z) :
    range (fun φ : w703009 (w894713 ξ t Δ) => (φ.v821038 ξ, φ.val t)) = Z.w715738 := by
  obtain ⟨hdisc, ⟨P, hP, -, w441061⟩, -⟩ := id w512847
  have w877104 : ∀ q : v506607 n × ℂ, MvPolynomial.eval q.1 Z.w739387 = w435582 q (C Δ) := fun q => by
    rw [hdisc, w762074]
  ext q
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP, w106802]
      exact φ.w458318 ((w441061 P).2 dvd_rfl)
    · rw [w877104]
      exact φ.w344247 w512847
  · rintro ⟨h0, hd⟩
    rw [w877104] at hd
    have w776244 : ∀ S : Polynomial (MvPolynomial (Fin n) k), w288685 ξ t S = 0 → w435582 q S = 0 :=
      fun S hS => by
        obtain ⟨Q, rfl⟩ := (w441061 S).1 hS
        rw [map_mul, ← w106802, ← hP, h0, zero_mul]
    let φ : w703009 (w894713 ξ t Δ) := w795208 w512847 q w776244 hd
    refine ⟨φ, Prod.ext (funext fun i => ?_) ?_⟩
    · change φ.val (ξ i) = q.1 i
      rw [φ.w557432 (w652504 i)]
      change w193424 w512847 q (ξ i) = q.1 i
      rw [w931599 w512847 w776244 hd (w652504 i) (e := 0) (S := C (MvPolynomial.X i)) (by simp [w288685])]
      simp [w435582]
    · change φ.val t = q.2
      rw [φ.w557432 w571199]
      change w193424 w512847 q t = q.2
      rw [w931599 w512847 w776244 hd w571199 (e := 0) (S := X) (by simp [w288685])]
      simp [w435582]

end Range

theorem w034602 : w009306 := by
  intro k K _ _ _ _ n ξ t Δ Z w512847
  refine ⟨w931486 w512847, w378920 w512847, w765690 w512847,
    fun S => ⟨w786272 w652504 w571199 S, fun φ => ?_⟩,
    fun s hs => w848775 w512847 hs⟩
  rw [w106802]
  exact φ.w792210 S

end w439130.w705092.v746865
