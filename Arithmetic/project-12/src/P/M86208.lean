module

public import P.M66245
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial

namespace w050876

section w410055

variable {σ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem w002415 : v992012 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w439130.w966260.w930355.w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [w439130.w966260.w930355.w161731.w775602]; rfl

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w439130.w966260.w930355.w526300 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, w439130.w966260.w930355.w161731.w289370]; norm_num

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change w439130.w966260.w930355.w526300 (-P) ≤ 2 ^ g
  rw [w439130.w966260.w930355.w161731.w423254]; exact hP.2

theorem w248387 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P) (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w439130.w966260.w930355.w161731.w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w524220 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, v992012 a (f i)) :
    v992012 (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w002415
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact w248387 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem w266155 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P) (k : ℕ) : v992012 (k * a) (P ^ k) := by
  simpa using w524220 (Finset.range k) (fun _ => P) fun _ _ => hP

theorem w783976 {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem w365870 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, v992012 g (b k)) :
    w596923 g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [w783976]
  split_ifs
  · exact hb _
  · exact w231464 g

theorem w578467 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, v992012 g (b k)) :
    w596923 g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (w365870 b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, w783976]
  split_ifs with h₁ h₂
  · omega
  · simpa using w586498 (Nat.zero_le g) w002415
  · simpa using w480969 (hb _)
  · simpa using w231464 g

end w410055

section w843992

variable {G : ℕ → ℕ}

theorem v190449 (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem w324033 (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact v190449 hG _)

theorem v312080 (hG : w767388 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem w778085 (hG : w767388 G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w863971 (hG : w767388 G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (w778085 hG _)

end w843992

section Algebra

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w732596 {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem w705369 (X : v386368) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact w732596 _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem v093863 {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (p %ₘ minpoly L t).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem w294484 {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def w103590 : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem w579349 (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (w103590 c x P) = w021680 c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem w276559 (P : MvPolynomial (γ ⊕ ι) ℤ) : w021680 c x P = aeval (Sum.elim c x) P := by
  rw [w021680, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem w836320 (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x t a = Polynomial.aeval t (a.map (w103590 c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (w103590 c x) = w021680 c x from
      RingHom.ext (w579349 c x)]
  rfl

end Evaluation

section w991617

variable {G : ℕ → ℕ}

theorem w934832 (hR : v074912.v801307 G) (E : w198150) {N : ℕ} {t : E.K} (ht : w854558 N E.y t) {k : ℕ}
    (hk : k ≤ N) : w854558 (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, w586498 (by simpa using hk) (w266155 (w721313 ()) k),
      w586498 (Nat.zero_le N) w002415, by simp, by simp⟩

theorem w722959 (hR : v074912.v801307 G) (E : w198150) {N : ℕ} {ι : Type} (v : ι → E.K)
    (w573381 : ∀ i, w854558 N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : v992012 N P) :
    w854558 (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ w573381 ⟨P, 1, hP, w586498 (Nat.zero_le N) w002415, by simp, by simp⟩

theorem w909577 (hG : w767388 G) (hSp : v074912.Span G) (hQ : v074912.Quot G) (E : w198150) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (w573381 : E.w889322 N v) (hz : E.w889322 N z)
    (hx : w854558 N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, v992012 (G (G N)) (p k) ∧
      v992012 (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x w573381 hz hx hmem
  have h := v190449 hG N
  have hv' : E.w889322 (G N) v := ⟨w573381.1.trans h, w573381.2.1.trans h, fun l => w968506 h (w573381.2.2 l)⟩
  have hq : ∀ k, w913216 (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end w991617

theorem w893972 {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem w159122 {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, v992012 m (p k))
    (hq : ∀ k, v992012 m (q k)) (k : Fin n) : v992012 (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  w586498 (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (w248387 (hp k) (w524220 _ _ fun i _ => hq i))

theorem w294983 {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, v992012 m (q k)) :
    v992012 (n * m) (∏ k, q k) := by
  simpa using w524220 Finset.univ q fun k _ => hq k

end w050876

open w050876 in
theorem w686574 : w050876 := by
  intro G G' hL w080602 g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨w571516, hR, -, -, hQ, hSp, -, -, -, -, -, w895930⟩ := w080602
  classical
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w324033 hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have w251034 : ∀ i, w854558 g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have w946385 : ∀ N, g ≤ N → E.w889322 N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => w968506 h (w251034 i)⟩
  obtain ⟨w741417, -, w823514, w208439, hd, w094539⟩ := w895930 E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (w946385 g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => w705369 X c hS.base (w l)
  obtain ⟨d, w760176⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) w741417).natDegree = d := ⟨_, rfl⟩
  rw [w760176] at hd
  have w110546 : d ≤ G^[1] g := hd
  have w046838 : w854558 (G^[1] g) y w741417 := w823514
  have w238426 : ∀ k ≤ d, w854558 (G^[2] g) y (w741417 ^ k) := fun k hk =>
    w934832 hR E w046838 (hk.trans w110546)
  have w489349 : w741417 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => w741417 ^ (k : ℕ)) :=
    v093863 w208439 w760176.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ w741417) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := w909577 hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => w741417 ^ (k : ℕ)) (w741417 ^ d) (w946385 _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => w238426 k k.2.le⟩ (w238426 d le_rfl) w489349
  have hp : ∀ k, v992012 (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, v992012 (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := w110546.trans (it (by norm_num))
  have w570746 : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    w863971 hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have w917417 : ∀ k, v992012 (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine w586498 ?_ (w248387 (w159122 p q hp hq k) (w266155 (w294983 q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have w703229 : w596923 (G^[5] g) W := hW ▸ w578467 b (w110546.trans (it (by norm_num))) w917417
  have w000035 : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have w627810 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have w307765 : w021680 c X.T (∏ i, q i) ≠ 0 := by
    rw [w276559, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, w370961⟩ : ∃ ϑ, ϑ = w021680 c X.T (∏ i, q i) * w741417 := ⟨_, rfl⟩
  have hδ : w854558 (G^[6] g) y (w021680 c X.T (∏ i, q i)) := by
    rw [w276559]
    exact w722959 hR E (N := G^[5] g) _ (fun i => w968506 (h0 5) (w251034 i))
      (w586498 (by omega) (w294983 q hq))
  have w140698 : w854558 (G^[7] g) y ϑ := by
    rw [w370961]
    exact (w571516 E (G^[6] g) _ _ hδ (w968506 (it (by norm_num)) w046838)).2.1
  have w462571 : ∀ k ≤ d, w854558 (G^[8] g) y (ϑ ^ k) := fun k hk =>
    w934832 hR E w140698 (hk.trans (w110546.trans (it (by norm_num))))
  have w504095 : IsIntegral (gen (Sum.elim c X.T)) w741417 := w208439.isIntegral
  have w178721 : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := w705369 X c hS.base ϑ
  have w596670 := w178721.isIntegral
  have w191601 : w103590 c X.T (∏ i, q i) ≠ 0 := fun h => w307765 (by rw [← w579349, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {w741417} := by
    rw [w370961, ← w579349]
    exact w294484 _ w191601 w741417
  have w795580 : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← w760176, ← IntermediateField.adjoin.finrank w596670, ← IntermediateField.adjoin.finrank w504095, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {w741417}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (w094539 l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have w547309 : w930919 c X.T ϑ W = 0 := by
    have w220495 : ∀ k : Fin d, w021680 c X.T (b k) * ϑ ^ (k : ℕ) =
        w021680 c X.T (∏ i, q i) ^ d * (a k * w741417 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : w021680 c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = w021680 c X.T (∏ i, q i) * a k := by
        rw [w276559, w276559]
        exact w893972 _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (w021680 c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, w370961, mul_pow]
      calc _ = w021680 c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * w741417 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => w220495 k, ← Finset.mul_sum, ← hsum, w370961, mul_pow, sub_self]
  have w235466 : (W.map (w103590 c X.T)).natDegree = d := by
    rw [w627810.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some w000035]
  have w399536 : W.map (w103590 c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic w596670) (w627810.map _)
      (minpoly.dvd _ _ (by rw [← w836320]; exact w547309)) (by rw [w235466, w795580])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, w968506 ((it (by norm_num)).trans (hG' g)) w140698,
    ⟨w703229.1.trans h5, fun k => w586498 h5 (w703229.2 k)⟩, w627810, w547309, ?_, ?_, ?_⟩
  · rw [w836320, ← Polynomial.derivative_map, w399536]
    exact (minpoly.irreducible w596670).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra w713276
    have w428092 : a'.map (w103590 c X.T) ≠ 0 := fun h => w713276 (by
      rw [← w579349, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ w428092 (by rw [← w836320]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero w596670), w795580] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq w000035))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => w324033 hG h g'
    have w918091 : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => v312080 hG i hg'
    have w794527 : d ≤ G^[8] g' := w110546.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, w211822, w306323⟩ := w909577 hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (w946385 _ (hg'.trans (w918091 8)))
      ⟨by show Fintype.card τ ≤ _; have := w918091 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => w968506 (hgg 8) (w462571 k k.2.le)⟩ (w968506 (w918091 8) hx)
      (v093863 w178721 w795580.le (htop x))
    have hp₂ : ∀ k, v992012 (G^[10] g') (p₂ k) := fun k => (w306323 k).1
    have hq₂ : ∀ k, v992012 (G^[10] g') (q₂ k) := fun k => (w306323 k).2.1
    have w149503 : d ≤ G^[10] g' := w794527.trans (it' (by norm_num))
    have w331110 : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      w863971 hG g' le_rfl
    have w860464 : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ w149503
    have w206190 : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      w586498 (by omega) (w294983 q₂ hq₂),
      w365870 _ (by omega) fun k => w586498 (by omega) (w159122 p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [w276559, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (w306323 k).2.2.1
    · rw [w211822, Finset.mul_sum]
      simp only [w930919, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w276559, w276559, w893972 _ a₂ p₂ q₂ (fun k => (w306323 k).2.2.2) k]
      ring

end w439130.V.w618655.Field
