module
public import P.M09459
public import P.M11140

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655
open w439130.V.w214750.v126221 (subst w030355)

namespace w720699

theorem w811663 {γ ι S : Type} [CommRing S] [Algebra ℚ S] (c : γ → ℚ) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : w021680 (algebraMap ℚ S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [w021680, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [w021680, subst] at hp ⊢ <;> rw [hp]

theorem w155648 {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} (hT : AlgebraicIndependent ℚ T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : w021680 (algebraMap ℚ K ∘ c) T f = 0) : w021680 (algebraMap ℚ S ∘ c) t f = 0 := by
  rw [w811663] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem w644490 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, w021680 c t (P.coeff k) = 0) : w930919 c t θ P = 0 := by
  rw [w930919, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem w971469 {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hT : AlgebraicIndependent ℚ T) (hW : W.Monic)
    (w159613 : w439130.V.w972680.v896987 (algebraMap ℚ K ∘ c) T ϑ W) (w547309 : w930919 (algebraMap ℚ K ∘ c) T ϑ W = 0)
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : w930919 (algebraMap ℚ K ∘ c) T ϑ P = 0) (t : ι → S) (θ : S)
    (hθ : w930919 (algebraMap ℚ S ∘ c) t θ W = 0) : w930919 (algebraMap ℚ S ∘ c) t θ P = 0 := by
  have hsplit := Polynomial.modByMonic_add_div P W
  have w000881 : ∀ {R : Type} [CommRing R] (c' : γ → R) (t' : ι → R) (θ' : R), w930919 c' t' θ' W = 0 →
      w930919 c' t' θ' P = w930919 c' t' θ' (P %ₘ W) := by
    intro R _ c' t' θ' h0
    conv_lhs => rw [← hsplit]
    simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
    rw [h0, zero_mul, add_zero]
  have hR := w159613 (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW) (by rw [← w000881 _ _ _ w547309]; exact hP)
  rw [w000881 _ _ _ hθ]
  exact w644490 _ _ _ _ fun k => w155648 c hT t (hR k)

theorem w917806 {γ ι F : Type} [CommRing F] (c : γ → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c q).totalDegree ≤ q.totalDegree := by
  have hf : ∀ i, (Sum.elim (fun k => C (c k)) X i : MvPolynomial ι F).totalDegree ≤ 1 := by
    rintro (k | k)
    · simp
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  unfold subst
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι F)) (q.coeff m) = C ((q.coeff m : F)) by simp, totalDegree_C, zero_add,
    Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (Sum.elim (fun k => C (c k)) X i ^ m i : MvPolynomial ι F).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ = m.degree := rfl
    _ ≤ q.totalDegree := le_totalDegree hm

open w439130.V.w214750.v126221.w163626 in
theorem w948623 {γ K : Type} {s : ℕ} [Fintype γ] [Field K] [Algebra ℚ K] {G : ℕ → ℕ} (hQ : w332159 G)
    (c : γ → ℚ) {T : Fin s → K} {q : MvPolynomial (γ ⊕ Fin s) ℤ} {N : ℕ} (hq : v992012 N q)
    (hgen : w021680 (algebraMap ℚ K ∘ c) T q ≠ 0) {t : Fin s → ℚ} (hz : w021680 c t q = 0) :
    w739731 N (G N * (1 + ∑ k, ht (c k))) t := by
  refine ⟨subst c q, fun h => hgen ?_, (w917806 c q).trans hq.1, fun α => ?_, ?_⟩
  · rw [w811663, h, map_zero]
  · rw [v609126]
    refine hQ N ℚ γ c _ ⟨_, 1, w531472 hq α, ?_, by simp, by simp⟩
    exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩
  · have := w811663 (S := ℚ) c t q
    rw [← hz, ← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm

def w149695 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (f : MvPolynomial ι ℤ) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  ∑ α ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff α)) * (∏ l ∈ α.support, A l ^ α l) *
    B ^ (f.totalDegree - α.degree)

theorem w376422 {γ ι S : Type} {s : ℕ} [Field S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : w930919 c t θ B ≠ 0) :
    w930919 c t θ (w149695 B A f) =
      w930919 c t θ B ^ f.totalDegree * aeval (fun l => w930919 c t θ (A l) / w930919 c t θ B) f := by
  simp only [w149695, w930919, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    div_pow, Finset.prod_div_distrib]
  simp only [w930919] at hB
  rw [pow_sub₀ _ hB hle]
  simp only [w021680, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [Finset.prod_pow_eq_pow_sum]
  change _ = _ / _ ^ α.degree
  ring

theorem w304258 {γ σ K : Type} [Fintype σ] [DecidableEq σ] {s r : ℕ} [Field K] [Algebra ℚ K]
    (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (x' : σ ⊕ Fin r → K) (w769879 : K) (hT : AlgebraicIndependent ℚ fun j => x' (.inl (e j)))
    (w159613 : w439130.V.w972680.v896987 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.W)
    (w547309 : w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.W = 0)
    (hB : w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.B ≠ 0)
    (hA : ∀ l, w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.B * x' l =
      w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 (𝒮.A l))
    (hρ : ∀ i, aeval x' (ρ i) = 0) : 𝒮.v225906 ρ c e := by
  intro S' _ _ t ϑ hreg
  obtain ⟨hW, -, w713276⟩ := hreg
  have hBs : ∀ l, w930919 (algebraMap ℚ S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    w713276 l (by rw [w156643.v724479, h, div_zero])
  have hx' : (fun l => w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 (𝒮.A l) /
      w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879 (w149695 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [w376422 _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := w971469 c hT 𝒮.monic w159613 w547309 hgen t ϑ hW
    rw [w376422 _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : w930919 (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) w769879
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [w021680]
    have h := w971469 c hT 𝒮.monic w159613 w547309 hgen t ϑ hW
    simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [w156643.v724479, div_eq_iff (hBs (.inl (e j))), w930919, w930919, sub_eq_zero.1 h]
    simp [w021680, mul_comm]

theorem w377777 {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : f (w021680 c t P) = w021680 (f ∘ c) (f ∘ t) P := by
  have h : f.comp (w021680 c t) = w021680 (f ∘ c) (f ∘ t) :=
    MvPolynomial.ringHom_ext (fun a => by simp [w021680]) (by rintro (k | k) <;> simp [w021680])
  exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* S => φ P) h

theorem w417466 {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R) (θ : R)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : f (w930919 c t θ P) = w930919 (f ∘ c) (f ∘ t) (f θ) P := by
  rw [w930919, w930919, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => w377777 f c t P

theorem w284044 {γ ι F : Type} [CommRing F] (c : γ → F) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (pderiv (.inr l) P) = pderiv l (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k
    · simp [subst, Derivation.leibniz, hp, mul_comm]
    · simp only [subst] at *
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, Sum.elim_inr]
      by_cases h : k = l
      · subst h; simpa [mul_comm] using hp
      · simpa [h, Ne.symm h, mul_comm] using hp


theorem w693248 {γ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra ℚ K] (A : Subring K)
    (φ : A →+* ℚ) (c : γ → ℚ) (w929975 : γ → A) (w970366 : ∀ k, (w929975 k : K) = algebraMap ℚ K (c k)) (hφc : ∀ k, φ (w929975 k) = c k)
    (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → ℚ) (w827762 : ∀ l, φ (xA l) = x l)
    (w579418 : ∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0)
    (hx : w991101 T (fun i => subst c (ρ i)) x) : w991101 T (fun i => subst c (ρ i)) fun l => (xA l : K) := by
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => w021680 w929975 xA (pderiv (.inr l.1) (ρ i.1))
  have w107972 : ∀ {S : Type} [Field S] [Algebra ℚ S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = w021680 (algebraMap ℚ S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [w811663, w284044]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [w107972, w377777]
    have e1 : (A.subtype ∘ w929975) = algebraMap ℚ K ∘ c := funext w970366
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [w107972, w377777]
    have e1 : (φ ∘ w929975) = algebraMap ℚ ℚ ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext w827762
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → ℚ) (a : ι → ℚ),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have w030415 : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a w674706
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [w674706 i i.2, zero_mul]), zero_add]
  have w557112 : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, w573381, w353089⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have w961853 := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun w353089 ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply w573381; funext l
    simpa [dite_eq_right l.2] using congrFun w961853 l.1
  have w401108 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply w557112; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨w579418, fun v w674706 w573381 => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero w401108 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := w573381 i.1 i.2
    rw [w030415 v _ w674706] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact w674706 l hl
  · exact congrFun hw ⟨l, hl⟩

end w720699
end w439130.V.v817492
