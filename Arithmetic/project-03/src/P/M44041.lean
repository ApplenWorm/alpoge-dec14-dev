module
public import P.M86291
public import P.M35996
public import P.M12021
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655

section w991617
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w586498 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P 0).1 h hP

private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w266155 (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem w954167 (hP : v992012 g P) (i : σ) : v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 hP i

private theorem w903527 (f : σ → τ) (hP : v992012 g P) : v992012 g (rename f P) :=
  (w951798 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w418337 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem w533231 (hP : v992012 g P) (ℓ : List σ) :
    v992012 (2 ^ ℓ.length * g) (ℓ.foldr (fun i R => pderiv i R) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    have := w954167 ih i
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this

end w991617

section OneVariable
variable {θ η : Type} [DecidableEq θ] [DecidableEq η]

private theorem w110377 (y : η) (c : MvPolynomial θ ℤ) :
    pderiv (Sum.inr y) (rename (Sum.inl : θ → θ ⊕ η) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X]

private theorem w967034 (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (Polynomial.derivative p).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rcases n with _ | n
    · simp [w110377]
    · simp [Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, w110377,
        pderiv_X]
      ring

private theorem w278343 {y y' : η} (h : y' ≠ y) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y') (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, w110377, pderiv_X, Pi.single_apply, h]

private theorem w855314 {F : Type} [CommRing F] (x : θ ⊕ η → F) (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    aeval x (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (p.map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c => simp [aeval_rename]

private theorem w940375 {s : ℕ} (y : η) {p : Polynomial (MvPolynomial θ ℤ)} (hp : w596923 s p) :
    v992012 (3 * s + 1) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine w586498 ?_ (w418337 _ _ fun i hi => w586498 (g := s + i * 1) (g' := 2 * s) ?_
    (w248387 (w903527 Sum.inl (hp.2 i)) (w266155 (w721313 _) i)))
  · rw [Finset.card_range]; have := hp.1; omega
  · have := Finset.mem_range.mp hi; have := hp.1; omega

end OneVariable

private theorem w144809 {F : Type} [Field F] [CharZero F] (z : F) :
    ∀ p : Polynomial F, p ≠ 0 → p.eval z = 0 → ∃ k < p.natDegree,
      (Polynomial.derivative^[k] p).eval z = 0 ∧ (Polynomial.derivative^[k + 1] p).eval z ≠ 0 := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp hz
    have w795580 : p.natDegree ≠ 0 := by
      intro h
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hz
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hz, map_zero])
    by_cases h0 : (Polynomial.derivative p).eval z = 0
    · have w713276 : Polynomial.derivative p ≠ 0 :=
        fun h => w795580 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (Polynomial.derivative p).natDegree < d := hd ▸ Polynomial.natDegree_derivative_lt w795580
      obtain ⟨k, hk, h1, h2⟩ := ih _ hlt _ rfl w713276 h0
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply],
        by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, Nat.pos_of_ne_zero w795580, hz, h0⟩

private theorem w348737 {θ η F : Type} [Fintype θ] [Fintype η] [DecidableEq θ] [DecidableEq η]
    [Field F] [CharZero F] (I : Ideal (MvPolynomial (θ ⊕ η) ℤ)) (s : ℕ)
    (hI : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧ w596923 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I)
    (x : θ ⊕ η → F) (hx : ∀ G ∈ I, aeval x G = 0) :
    ∃ ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ, (∀ i, v992012 (2 ^ s * (3 * s + 1)) (ρ i)) ∧
      w991101 (Finset.univ.filter fun t => t.isLeft) ρ x := by
  choose q w295639 hq w403134 using hI
  have root : ∀ y, ∃ k ≤ s, aeval x ((Polynomial.derivative^[k] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 ∧
      aeval x ((Polynomial.derivative^[k + 1] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) ≠ 0 := by
    intro y
    have hz : ((q y).map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) = 0 := by
      rw [← w855314]; exact hx _ (w403134 y)
    obtain ⟨k, hk, h0, h1⟩ := w144809 (x (Sum.inr y)) _ ((w295639 y).map _).ne_zero hz
    refine ⟨k, (hk.le.trans Polynomial.natDegree_map_le).trans (hq y).1, ?_, ?_⟩
    · rw [w855314, ← Polynomial.iterate_derivative_map]; exact h0
    · rw [w855314, ← Polynomial.iterate_derivative_map]; exact h1
  choose k w099518 w532320 w578897 using root
  have w453135 : ∀ y j, (Polynomial.derivative^[j] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) =
      (pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
    intro y j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, w967034]
  have hbound : ∀ y j, v992012 (2 ^ j * (3 * s + 1)) ((pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)))) := by
    intro y j
    induction j with
    | zero => simpa using w940375 y (hq y)
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      exact w954167 ih _
  refine ⟨Sum.elim (fun _ => 0) fun y => (Polynomial.derivative^[k y] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)), ?_, ?_, ?_⟩
  · rintro (a | y)
    · exact (w951798 (θ ⊕ η) (θ ⊕ η) (2 ^ s * (3 * s + 1)) 0 0 0).2.1
    · simp only [Sum.elim_inr]
      rw [w453135]
      exact w586498 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (w099518 y))) (hbound y (k y))
  · rintro (a | y) hi
    · simp at hi
    · exact w532320 y
  · intro v w573381 hsum
    funext i
    rcases i with a | y
    · exact w573381 _ (by simp)
    · have h := hsum (Sum.inr y) (by simp)
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ => by rw [w573381 (Sum.inl a) (by simp), zero_mul]),
        zero_add, Finset.sum_eq_single y (fun y' _ hy' => by
          simp only [Sum.elim_inr]; rw [w278343 hy', map_zero, mul_zero]) (by simp)] at h
      simp only [Sum.elim_inr] at h
      rw [w967034, ← Function.iterate_succ_apply' Polynomial.derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (w578897 y)

private theorem w712624 {σ F : Type} [IsEmpty σ] [CommRing F] [CharZero F] (t : σ → F)
    {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval t H ≠ 0 := by
  have e : (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] F) = (Algebra.ofId ℤ F).comp (isEmptyAlgEquiv ℤ σ).toAlgHom :=
    MvPolynomial.algHom_ext fun i => isEmptyElim i
  intro h
  have h2 : algebraMap ℤ F (isEmptyAlgEquiv ℤ σ H) = 0 := (DFunLike.congr_fun e H).symm.trans h
  have h3 : isEmptyAlgEquiv ℤ σ H = 0 := (algebraMap ℤ F).injective_int (h2.trans (map_zero _).symm)
  exact hH ((isEmptyAlgEquiv ℤ σ).injective (h3.trans (map_zero _).symm))

private theorem v478784 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {G : ℕ → ℕ}
    (hG : w767388 G) (x : ι → F) (left : ι → Prop) (Q : ℕ → Prop) (hQ : ∀ b b', b ≤ b' → Q b → Q b') (s : ℕ)
    (step : ∀ s', s ≤ s' → ∀ (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), (∀ t ∈ T, left t) →
      (∀ i, v992012 s' (ρ i)) → w991101 T ρ x → w536890 (G s') (fun t : T => x t) ∨ Q (G s')) :
    ∀ (k : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (b : ℕ), (∀ t ∈ T, left t) → T.card ≤ k → s ≤ b →
      (∀ i, v992012 b (ρ i)) → w991101 T ρ x → Q (G ((G^[99])^[k] b)) := by
  intro k
  induction k with
  | zero =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, w152520, -, hH⟩ | hQb
    · obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      haveI : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
      exact absurd hH (w712624 _ w152520)
    · exact hQb
  | succ k ih =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, w152520, w954584, hH⟩ | hQb
    · have w428092 : map (algebraMap ℤ F) H ≠ 0 := fun h =>
        w152520 (MvPolynomial.map_injective _ (algebraMap ℤ F).injective_int (h.trans (map_zero _).symm))
      obtain ⟨ℓ, j, hℓ, hx'⟩ := w439130.V.w618655.v633830.v036057 ι ℤ F T ρ x H hx w428092 hH
      have hb' : b ≤ G^[99] b := hG.w016201 99 b
      have hnew : v992012 (G^[99] b) (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H)) := by
        refine w903527 _ (w586498 ?_ (w533231 w954584 ℓ))
        have h1 : G b ≤ G^[1] b := le_rfl
        have h2 : 2 ^ ℓ.length ≤ G^[2] b :=
          (Nat.pow_le_pow_right two_pos (hℓ.trans w954584.1)).trans (hG.w089393 h1)
        exact (hG.v904578 h2 (hG.up h1 (by norm_num))).trans (hG.w324033 (by norm_num) le_rfl)
      have := ih (T.erase j) _ (G^[99] b) (fun t ht => hl t (Finset.mem_of_mem_erase ht))
        (by rw [Finset.card_erase_of_mem j.2]; omega) (hb.trans hb')
        (fun i => by
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hnew
          · rw [Function.update_of_ne hij]; exact w586498 hb' (hρ i)) hx'
      rwa [Function.iterate_succ_apply]
    · refine hQ _ _ (hG.1 ?_) hQb
      rw [← Function.iterate_mul]
      exact hG.w016201 _ b

public theorem w121410 : w266858 := by
  intro G G' w513829 w424931 s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ w240261 w947525 w872332 hcol w926297
  classical
  have hG := w513829.1
  have st := w424931 s g n b 𝒞 𝓗 L L' y x a₀ E₀ w240261 w947525 w872332 hcol w926297
  obtain ⟨ρ, hρ, hx⟩ := w348737 𝒞.I s w240261.integral x w926297.isOpen.1
  have hcard : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ s := by have := w240261.w849280; omega
  have hQ : ∀ C C' : ℕ, C ≤ C' → w098372 g n C y → w098372 g n C' y := fun C C' h hC => by
    unfold w098372 at *
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  have key := v478784 hG x (fun t => t.isLeft = true) (fun C => w098372 g n C y) hQ s
    (fun s' hs' T ρ hl hρ hx => st s' hs' T ρ hl hρ hx) (Fintype.card (𝒞.θ ⊕ 𝒞.η)) _ ρ
    (2 ^ s * (3 * s + 1) + s) (fun t ht => (Finset.mem_filter.mp ht).2) (Finset.card_le_univ _)
    (Nat.le_add_left _ _) (fun i => w586498 (Nat.le_add_right _ _) (hρ i)) hx
  refine hQ _ _ ?_ key
  have h0 : 2 ^ s * (3 * s + 1) + s ≤ G^[99] s := by
    have a3 : s + 3 ≤ G^[3] s := hG.w877084 3 s
    have w823203 : 3 ≤ G^[3] s := by omega
    have w258653 : 3 * (s + 3) ≤ G^[4] s := hG.v904578 w823203 a3
    have p1 : 2 ^ s ≤ G^[1] s := hG.w089393 (i := 0) le_rfl
    have w682313 : 2 ^ s * (3 * s + 1) ≤ G^[5] s :=
      (Nat.mul_le_mul_left _ (by omega : 3 * s + 1 ≤ 3 * (s + 3))).trans
        (hG.v904578 (hG.up p1 (by norm_num)) w258653)
    exact hG.up (hG.v707039 w682313 (hG.w016201 5 s)) (by norm_num)
  have hrec := hG.w230601 (b := s) (n := Fintype.card (𝒞.θ ⊕ 𝒞.η))
    (x := fun j => (G^[99])^[j] (2 ^ s * (3 * s + 1) + s)) (hcard.trans (hG.w016201 97 s)) h0
    (fun j _ => (Function.iterate_succ_apply' _ _ _).le)
  exact (hG.w324033 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hrec.trans (w513829.2 s))

end w439130.w611278.w960669
