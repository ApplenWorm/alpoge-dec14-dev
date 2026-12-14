module
public import P.M86687

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w238577.w534390
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem w206972 (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.w481404 c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    w930919 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := w930919 c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - w930919 c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      w930919 c t ϑ (𝒮.A l) - (e 𝒮.B m - w930919 c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      w930919 c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [w156643.w481404, w156643.v739766, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem w445539 (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim z y) l - 𝒮.w481404 c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := w206972 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem w877327 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim z y) l * 𝒮.v015178 c t ϑ I -
        ∑ i, 𝒮.w481404 c t ϑ (Sum.elim z y) (I i) * 𝒮.v015178 c t ϑ (Function.update I i l) =
      𝒮.w481404 c t ϑ (Sum.elim z y') l * 𝒮.v015178 c t ϑ I -
        ∑ i, 𝒮.w481404 c t ϑ (Sum.elim z y') (I i) * 𝒮.v015178 c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have w346771 : 𝒮.v015178 c t ϑ I = M.det := rfl
  have w500772 : ∀ i, 𝒮.v015178 c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold w156643.v015178
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have w652731 : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.w481404 c t ϑ (Sum.elim z y) l' =
      𝒮.w481404 c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← w445539 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [w500772, w346771, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← w652731, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem w878559 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (w573381 : ∀ j, 𝒮.w481404 c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim z y) l * 𝒮.v015178 c t ϑ I =
      𝒮.w481404 c t ϑ (Sum.elim z y') l * 𝒮.v015178 c t ϑ I -
        ∑ i, 𝒮.w481404 c t ϑ (Sum.elim z y') (I i) * 𝒮.v015178 c t ϑ (Function.update I i l) := by
  rw [← w877327 𝒮 c t ϑ I z y y' l]
  simp [w573381]

end Linear

section w253448
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))
  (w292559 : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (w292559 g)) (fun i => X (some i)))) (X none)

def v779970 {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem w836320 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 (algebraMap k S ∘ w292559) t ϑ h = aeval (v779970 t ϑ) (subst w292559 h) := by
  unfold w930919 v779970 subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [w021680]
    · intro i; cases i <;> simp [w021680]
  · simp

def w858344 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst w292559 (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def w852560 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  w858344 w292559 ζ h * subst w292559 (Polynomial.derivative 𝒮.W) - subst w292559 (Polynomial.derivative h) * w858344 w292559 ζ 𝒮.W

theorem w938973 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * w930919 (algebraMap k S ∘ w292559) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (v779970 t ϑ) (w858344 w292559 ζ h) := by
  simp [w858344, map_sum, w836320]

omit [Fintype σ] [DecidableEq σ] in
theorem w524200 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (v779970 t ϑ) (subst w292559 (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.v739766 (algebraMap k S ∘ w292559) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (v779970 t ϑ) (subst w292559 (Polynomial.derivative 𝒮.W)) = aeval (v779970 t ϑ) (w852560 𝒮 w292559 ζ h) := by
  have e := w938973 w292559 t ϑ ζ
  simp only [w156643.v739766, w836320] at *
  rw [e, e, w852560, map_sub, map_mul, map_mul]
  field_simp

def w788420 : MvPolynomial (Option (Fin s)) k :=
  subst w292559 (Polynomial.derivative 𝒮.W) * subst w292559 𝒮.B * ∏ l, subst w292559 (𝒮.A l)

def w055177 (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (w852560 𝒮 w292559 ζ (𝒮.A l) * subst w292559 𝒮.B - w852560 𝒮 w292559 ζ 𝒮.B * subst w292559 (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst w292559 (𝒮.A l')

theorem w372883 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (v779970 t ϑ) (w788420 𝒮 w292559) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.w481404 (algebraMap k S ∘ w292559) t ϑ (algebraMap k S ∘ ζ) l * aeval (v779970 t ϑ) (w788420 𝒮 w292559) =
      aeval (v779970 t ϑ) (w055177 𝒮 w292559 ζ l) := by
  have w728137 := Finset.mul_prod_erase Finset.univ (fun l => aeval (v779970 t ϑ) (subst w292559 (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [w788420, map_mul, map_prod] at hP
  rw [← w728137] at hP
  have hw : aeval (v779970 t ϑ) (subst w292559 (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (v779970 t ϑ) (subst w292559 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (v779970 t ϑ) (subst w292559 (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := w524200 𝒮 w292559 t ϑ ζ (𝒮.A l) hw
  have hB := w524200 𝒮 w292559 t ϑ ζ 𝒮.B hw
  simp only [w156643.w481404, w788420, w055177, w836320, map_mul, map_sub, map_prod]
  rw [← w728137, ← hA, ← hB]
  field_simp

def w866497 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => w055177 𝒮 w292559 (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem w819072 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (v779970 t ϑ) (w788420 𝒮 w292559) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.v015178 (algebraMap k S ∘ w292559) t ϑ I * aeval (v779970 t ϑ) (w788420 𝒮 w292559) ^ s =
      aeval (v779970 t ϑ) (w866497 𝒮 w292559 I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (v779970 t ϑ)) (w788420 𝒮 w292559) ^ s = (aeval (v779970 t ϑ)) (w788420 𝒮 w292559) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [w156643.v015178, w866497, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, w372883 𝒮 w292559 t ϑ _ hP]

def w743162 (w614456 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  w055177 𝒮 w292559 (Sum.elim w614456 0) l * w866497 𝒮 w292559 I -
    ∑ i, w055177 𝒮 w292559 (Sum.elim w614456 0) (I i) * w866497 𝒮 w292559 (Function.update I i l)

theorem w596371 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (w614456 : γ → k)
    (hP : aeval (v779970 t ϑ) (w788420 𝒮 w292559) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (w573381 : ∀ j, 𝒮.w481404 (algebraMap k S ∘ w292559) t ϑ (Sum.elim (algebraMap k S ∘ w614456) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.w481404 (algebraMap k S ∘ w292559) t ϑ (Sum.elim (algebraMap k S ∘ w614456) y) l *
        aeval (v779970 t ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I) =
      aeval (v779970 t ϑ) (w743162 𝒮 w292559 w614456 I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ w614456) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim w614456 0 := by
    funext x; cases x <;> simp
  have hC := w878559 𝒮 (algebraMap k S ∘ w292559) t ϑ I (algebraMap k S ∘ w614456) y 0 w573381 l
  rw [hw0] at hC
  have hm := w819072 𝒮 w292559 t ϑ hP
  have hn := w372883 𝒮 w292559 t ϑ (Sum.elim w614456 0) hP
  have hsum : ∑ i, aeval (v779970 t ϑ) (w055177 𝒮 w292559 (Sum.elim w614456 0) (I i)) *
      aeval (v779970 t ϑ) (w866497 𝒮 w292559 (Function.update I i l)) =
      (aeval (v779970 t ϑ) (w788420 𝒮 w292559) ^ s * aeval (v779970 t ϑ) (w788420 𝒮 w292559)) *
        ∑ i, 𝒮.w481404 (algebraMap k S ∘ w292559) t ϑ (algebraMap k S ∘ Sum.elim w614456 0) (I i) *
          𝒮.v015178 (algebraMap k S ∘ w292559) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [w743162, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (v779970 t ϑ) (w788420 𝒮 w292559) ^ s * aeval (v779970 t ϑ) (w788420 𝒮 w292559)) * hC

end w253448

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def w475112 (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def w149695 (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), w475112 M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem w719305 (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (w475112 M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [w475112, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : m.degree ≤ M := (le_totalDegree hm).trans hp
  have w728137 : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [w728137, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel w795580, pow_add, Nat.add_sub_cancel]
  field_simp

theorem w863307 (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (w149695 Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), w149695, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, w719305 φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem w980681 {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem w843712 {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w980681 (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem w556047 {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem w204629 {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem w850505 (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end w439130.v262029.w988133.v645707.w238577.w534390
