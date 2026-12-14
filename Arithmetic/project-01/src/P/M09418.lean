import P.M28078
set_option autoImplicit false

namespace w740347.w761908
open MvPolynomial IntermediateField w955610 w955610.w496948
noncomputable section
variable {k L L' ι ι' : Type} [Field k] [Field L] [Field L'] [Algebra k L] {x : ι → L} {p : ι → k}

def w820043 (x : ι → L) (p : ι → k) : Subalgebra k (L × k) where
  carrier := {b | ∃ G H : MvPolynomial ι k, aeval p H ≠ 0 ∧ aeval x H * b.1 = aeval x G ∧ aeval p H * b.2 = aeval p G}
  mul_mem' := by
    rintro a b ⟨G, H, h1, h2, h3⟩ ⟨G', H', w860464, h2', w977972⟩
    refine ⟨G * G', H * H', by rw [map_mul]; exact mul_ne_zero h1 w860464, ?_, ?_⟩
    · rw [map_mul, map_mul, ← h2, ← h2', Prod.fst_mul]; ring
    · rw [map_mul, map_mul, ← h3, ← w977972, Prod.snd_mul]; ring
  add_mem' := by
    rintro a b ⟨G, H, h1, h2, h3⟩ ⟨G', H', w860464, h2', w977972⟩
    refine ⟨G * H' + G' * H, H * H', by rw [map_mul]; exact mul_ne_zero h1 w860464, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, ← h2, ← h2', Prod.fst_add]; ring
    · rw [map_add, map_mul, map_mul, map_mul, ← h3, ← w977972, Prod.snd_add]; ring
  algebraMap_mem' c := ⟨C c, 1, by simp, by simp, by simp⟩

theorem w284150 (i : ι) : (x i, p i) ∈ w820043 x p := ⟨X i, 1, by simp, by simp, by simp⟩
theorem w731348 (h : w001567 k x ≤ w001567 k p) {b : L} {c c' : k} (h1 : (b, c) ∈ w820043 x p) (h2 : (b, c') ∈ w820043 x p) : c = c' := by
  obtain ⟨G, H, a1, a2, a3⟩ := sub_mem h1 h2
  have : aeval p G = 0 := h (w780236.2 (by rw [← a2]; simp))
  rw [this, mul_eq_zero, or_iff_right a1] at a3
  exact sub_eq_zero.1 a3
theorem w601054 {u : ι' → L} {z : ι' → k} (h : ∀ j, (u j, z j) ∈ w820043 x p) (P : MvPolynomial ι' k) :
    (aeval u P, aeval z P) ∈ w820043 x p := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact (w820043 x p).algebraMap_mem a
  | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact mul_mem hP (h i)
theorem w334399 (h0 : w001567 k x ≤ w001567 k p) {u : ι' → L} {z : ι' → k} (h : ∀ j, (u j, z j) ∈ w820043 x p) : w001567 k u ≤ w001567 k z :=
  fun P hP => w731348 h0 (w601054 h P) (by rw [w780236.1 hP]; exact zero_mem _)
theorem w144029 [Algebra k L'] (τ : k →+* k) (ψ : L →+* L') (h : ∀ c, ψ (algebraMap k L c) = algebraMap k L' (τ c)) {y : ι → L'}
    (hy : ∀ i, ψ (x i) = y i) (P : MvPolynomial ι k) : ψ (aeval x P) = aeval y (MvPolynomial.map τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, map_X, aeval_X, hy]
theorem w201548 (τ : k →+* k) (ψ : L →+* L) (h : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) (hp : ∀ i, τ (p i) = p i)
    {b : L} {c : k} (hb : (b, c) ∈ w820043 x p) : (ψ b, τ c) ∈ w820043 x p := by
  obtain ⟨G, H, a1, a2, a3⟩ := hb
  have e := w144029 τ τ (fun _ => rfl) hp
  refine ⟨MvPolynomial.map τ G, MvPolynomial.map τ H, ?_, ?_, ?_⟩
  · rw [← e]; exact (map_ne_zero τ).2 a1
  · rw [← h, ← h, ← a2, map_mul]
  · rw [← e, ← e, ← a3, map_mul]

section
variable (h : Top k x) {Y : Set (ι → k)} (hY : ∀ p ∈ Y, w001567 k x ≤ w001567 k p) (hd : ∀ G ∉ w001567 k x, ∃ p ∈ Y, aeval p G ≠ 0)
include h hY hd
theorem Top.w126450 [Finite ι'] (u : ι' → L) {b : L} (hb : b ≠ 0) :
    ∃ p ∈ Y, ∃ z : ι' → k, (∀ j, (u j, z j) ∈ w820043 x p) ∧ ∀ c, (b, c) ∈ w820043 x p → c ≠ 0 := by
  haveI := Fintype.ofFinite ι'
  choose G H h1 h2 using fun o : Option ι' => h (o.elim b⁻¹ u)
  obtain ⟨p, hp, h3⟩ := hd (∏ o, H o) (by rw [w780236, map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => h1 o)
  rw [map_prod, Finset.prod_ne_zero_iff] at h3
  have h4 : ∀ o : Option ι', (o.elim b⁻¹ u, aeval p (G o) / aeval p (H o)) ∈ w820043 x p := fun o =>
    ⟨G o, H o, h3 o (Finset.mem_univ _), by rw [h2 o]; exact mul_div_cancel₀ _ (h1 o), mul_div_cancel₀ _ (h3 o (Finset.mem_univ _))⟩
  refine ⟨p, hp, _, fun j => h4 (some j), fun c hc h0 => ?_⟩
  have h5 : (b * b⁻¹, c * _) ∈ w820043 x p := mul_mem hc (h4 none)
  rw [mul_inv_cancel₀ hb, h0, zero_mul] at h5
  exact zero_ne_one (w731348 (hY p hp) h5 (one_mem _))

theorem Top.v761929 (V : Submodule k L) [Module.Finite k V] : ∃ (n : ℕ) (w : Module.Basis (Fin n) k V) (p : Fin n → ι → k),
    ∀ i, p i ∈ Y ∧ ∀ b : V, ((b : L), w.repr b i) ∈ w820043 x (p i) := by
  let S : Set (V →ₗ[k] k) := {f | ∃ p ∈ Y, ∀ b : V, ((b : L), f b) ∈ w820043 x p}
  have h1 : Submodule.span k S = ⊤ := Submodule.span_eq_top_of_ne_zero fun b hb => by
    let β := Module.finBasis k V
    obtain ⟨p, hp, z, a1, a2⟩ := h.w126450 hY hd (fun j => (β j : L)) (b := b) fun e => hb (Subtype.ext e)
    have a3 : ∀ b : V, ((b : L), β.constr k z b) ∈ w820043 x p := fun b => by
      have : (⊤ : Submodule k V) ≤ (Subalgebra.toSubmodule (w820043 x p)).comap (V.subtype.prod (β.constr k z)) := by
        rw [← β.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show ((β j : L), β.constr k z (β j)) ∈ w820043 x p
        rw [β.constr_basis]; exact a1 j
      exact this (Submodule.mem_top (x := b))
    exact ⟨β.constr k z, ⟨p, hp, a3⟩, a2 _ (a3 b)⟩
  obtain ⟨f, a1, a2, a3⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  choose p hp hp' using a1
  let β := Module.Basis.mk a3 (a2.trans h1).ge
  refine ⟨_, β.dualBasis.map (Module.evalEquiv k V).symm, p, fun i => ⟨hp i, fun b => ?_⟩⟩
  convert hp' i b using 2
  simp [β]
end

theorem w382262 [Fintype ι] {r : ℕ} (hr : ∀ j, r ≤ j → ∀ n, B k x (j + n) ≤ B k x n * B k x j) {w : ι' → L}
    (hw : B k x r ≤ Submodule.span k (Set.range w)) (m : ℕ) :
    B k x (r * (m + 1)) ≤ (homogeneousSubmodule ι' k (m + 1)).map (aeval w : MvPolynomial ι' k →ₐ[k] L).toLinearMap := by
  have h1 : B k x r ≤ (homogeneousSubmodule ι' k 1).map (aeval w : MvPolynomial ι' k →ₐ[k] L).toLinearMap :=
    hw.trans (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ⟨X j, isHomogeneous_X k j, aeval_X w j⟩))
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [Nat.mul_succ]
    refine (hr _ (Nat.le_mul_of_pos_right _ m.succ_pos) r).trans ((mul_le_mul' h1 ih).trans (Submodule.mul_le.2 ?_))
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact ⟨Q * P, IsHomogeneous.mul hQ hP, (map_mul (aeval w) Q P).trans (mul_comm _ _)⟩

theorem v798554 [IsAlgClosed k] [Fintype ι] (hh : Hom (w001567 k x)) (hx : x ≠ 0) {δ : ℕ} {F : ι → MvPolynomial ι k}
    (hF : ∀ j, (F j).IsHomogeneous δ) (nd : ∀ v : ι → k, w001567 k x ≤ w001567 k v → (fun j => aeval v (F j)) = 0 → v = 0) (i : ι) :
    x i ^ δ ∈ B k (fun j => aeval x (F j)) 1 := fun O hO => by
  obtain ⟨l, h1, h2⟩ := v277216 O hx
  have hu : ∀ i, (x l)⁻¹ * x i ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ ((Valuation.pos_iff _).2 h1), ← h2]
    exact w975473 O x i
  let ψ : MvPolynomial ι k →+* O :=
    (aeval (fun i => (x l)⁻¹ * x i) : MvPolynomial ι k →ₐ[k] L).toRingHom.codRestrict O (w713358 hO hu)
  let J := (IsLocalRing.maximalIdeal O).comap ψ
  have w513829 : ∀ P, P ∈ J ↔ O.valuation (aeval (fun i => (x l)⁻¹ * x i) P) < 1 := fun P => O.valuation_lt_one_iff (ψ P)
  obtain ⟨j, hj⟩ : ∃ j, F j ∉ J := by_contra fun hn => by
    have h3 : (X l : MvPolynomial ι k) ∈ J := by
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) J, mem_vanishingIdeal_iff]
      intro v w573381
      rw [nd v (fun P hP => w573381 P ((w513829 P).2 (by
        rw [w780236.1 (w835049 hh (fun _ _ h _ => h) _ hP), map_zero]; exact zero_lt_one)))
        (funext fun j => w573381 _ (by_contra fun e => hn ⟨j, e⟩))]
      simp
    rw [w513829, aeval_X, inv_mul_cancel₀ h1, map_one] at h3
    exact lt_irrefl _ h3
  rw [w513829, not_lt, v526583 (hF j), map_mul, inv_pow, map_inv₀,
    one_le_inv_mul₀ ((Valuation.pos_iff _).2 (pow_ne_zero _ h1)), map_pow, ← h2] at hj
  rw [pow_one]
  exact (w738391 i δ O hO).trans (hj.trans (w975473 O (fun j => aeval x (F j)) j))

theorem w781881 {y : ι' → L} (h : ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (x i)) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ w001567 k x) ≤ Algebra.trdeg k (MvPolynomial ι' k ⧸ w001567 k y) := by
  rw [(w749787.w106149 x).1, (w749787.w106149 x).2, (w749787.w106149 y).1, (w749787.w106149 y).2]
  exact w749787.w345936 (by rintro _ ⟨i, rfl⟩; exact w749787.w369711 (h i))

theorem w770325 {y : ι → L} (h : ∀ i, IsIntegral (Algebra.adjoin k (Set.range y)) (x i)) (h1 : w001567 k x ≤ w001567 k y) {n : ℕ}
    (hn : Algebra.trdeg k (MvPolynomial ι k ⧸ w001567 k x) = n) : w001567 k y = w001567 k x := le_antisymm (fun g hg => by_contra fun a => by
  haveI : (w001567 k x).IsPrime := RingHom.ker_isPrime _
  haveI : (w001567 k y).IsPrime := RingHom.ker_isPrime _
  have := (add_le_add (w781881 h) le_rfl).trans (w749787.w310474 (Ideal.Quotient.factorₐ k h1) (Ideal.Quotient.factor_surjective h1)
    (g := Ideal.Quotient.mk _ g) (fun h => a (Ideal.Quotient.eq_zero_iff_mem.1 h)) (Ideal.Quotient.eq_zero_iff_mem.2 hg))
  rw [hn] at this
  exact Nat.not_succ_le_self n (by exact_mod_cast this)) h1

theorem v288850 [Finite ι'] {w : ι' → L} (h : ∀ j, IsIntegral (Algebra.adjoin k (Set.range x)) (w j)) (v : ι → k) :
    {z : ι' → k | w001567 k (Sum.elim x w) ≤ w001567 k (Sum.elim v z)}.Finite := by
  have h1 : ∀ j, ∃ q : Polynomial (MvPolynomial ι k), q.Monic ∧ q.eval₂ (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom (w j) = 0 :=
    fun j => by
    obtain ⟨p, hm, hp⟩ := h j
    obtain ⟨q, a1, -, a2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (aeval x : MvPolynomial ι k →ₐ[k] L).toRingHom)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
        rw [Polynomial.coeff_map]; exact (Algebra.adjoin_range_eq_range_aeval k x).le (p.coeff n).2) (hm.map (algebraMap _ L))
    exact ⟨q, a2, by rw [← Polynomial.eval_map, a1, Polynomial.eval_map, hp]⟩
  choose q hm hq using h1
  have h2 : ∀ {K : Type} [Field K] [Algebra k K] (v : ι → K) (z : ι' → K) j, aeval (Sum.elim v z)
      ((q j).eval₂ (rename Sum.inl : MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ ι') k).toRingHom (X (.inr j))) =
      (q j).eval₂ (aeval v : MvPolynomial ι k →ₐ[k] K).toRingHom (z j) := fun {K} _ _ v z j => by
    refine (Polynomial.hom_eval₂ _ _ (aeval (Sum.elim v z) : MvPolynomial (ι ⊕ ι') k →ₐ[k] K).toRingHom _).trans ?_
    congr 1
    · exact MvPolynomial.ringHom_ext (by simp) (by simp)
    · simp
  refine (Set.Finite.pi' fun j => Polynomial.finite_setOf_isRoot
    ((hm j).map (aeval v : MvPolynomial ι k →ₐ[k] k).toRingHom).ne_zero).subset fun z hz j => ?_
  show Polynomial.eval _ _ = 0
  rw [Polynomial.eval_map, ← h2]
  exact hz (w780236.2 ((h2 x w j).trans (hq j)))

end
end w740347.w761908
