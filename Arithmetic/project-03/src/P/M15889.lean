module
public import P.M90671

@[expose] public section

namespace w439130.w611278


section w684429

variable {R W : Type*} [CommRing R] [CommRing W]

open Polynomial in
private theorem w303015 (c F : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (w579870 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) :
    F.eval ρ = ∑ i : Fin d, (F %ₘ c).coeff i * ρ ^ (i : ℕ) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hlt : (F %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt F hc hc1
  have h1 : F.eval ρ = (F %ₘ c).eval ρ := by
    conv_lhs => rw [← modByMonic_add_div F c]
    simp [hρ]
  rw [h1, eval_eq_sum_range' hlt]
  exact (Fin.sum_univ_eq_sum_range (fun i => (F %ₘ c).coeff i * ρ ^ i) d).symm

open Polynomial in
private theorem w302564 (c h : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (w579870 : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) : h.eval ρ ∣ w880696 c d h := by
  classical
  set π := Ideal.Quotient.mk (Ideal.span {h.eval ρ})
  have hs : π (h.eval ρ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  set M := π.mapMatrix (w410636 c d h)
  set v : Fin d → _ := fun i => π (ρ ^ (i : ℕ))
  have w573381 : Matrix.vecMul v M = 0 := by
    funext j
    have hj := w303015 c (X ^ (j : ℕ) * h) hc hd w579870 ρ hρ
    simp only [eval_mul, eval_pow, eval_X] at hj
    have : Matrix.vecMul v M j = π (ρ ^ (j : ℕ) * h.eval ρ) := by
      rw [hj, map_sum]
      simp only [Matrix.vecMul, dotProduct, v, M, RingHom.mapMatrix_apply, Matrix.map_apply,
        w410636, w167703, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, map_mul, hs, mul_zero]
    rfl
  have w557112 : M.det • v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w M.adjugate) w573381
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul] using this
  have h0 : M.det = 0 := by
    have := congrFun w557112 ⟨0, w579870⟩
    simpa [v] using this
  have : π (w880696 c d h) = 0 := by
    rw [w880696, RingHom.map_det]
    exact h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

open Polynomial in
private theorem w655537 (φ : R →+* W) (c h : R[X]) (hc : c.Monic) (d : ℕ) :
    φ (w880696 c d h) = w880696 (c.map φ) d (h.map φ) := by
  rw [w880696, RingHom.map_det, w880696]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, w410636, w167703,
    Matrix.of_apply]
  rw [show (X ^ (j : ℕ) * h.map φ : W[X]) = (X ^ (j : ℕ) * h).map φ by simp,
    ← map_modByMonic φ hc, coeff_map]

end w684429

open w357961 w357961.w560388.w846893 MvPolynomial w121505

section w073423

private theorem w239867 {ι W : Type} [CommRing W] (T : ι → Prop) [DecidablePred T] (n : ι)
    (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (w506967 T n E) = f n ^ (E.support.sup (w986185 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (w986185 T)
  conv_rhs => rw [E.as_sum]
  simp only [w506967, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : w986185 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have w728137 : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ w986185 T m := by
    simp only [Finsupp.prod, w986185, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [w728137]
  have hD : f n ^ D = f n ^ (D - w986185 T m) * f n ^ w986185 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ w986185 T m * u ^ w986185 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - w986185 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w282911 (x : w300491 p (w121505 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x w197796)) (E : w433030 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval x (w146543 E) = U * w335304 x E := by
  classical
  unfold w146543
  rw [w239867 _ _ x _ (Ring.mul_inverse_cancel _ h₁)]
  rw [w239867 _ _ _ (Ring.inverse (x (den false))) (by
    simpa [w761997, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [w239867 _ _ _ (Ring.inverse (x w197796)) (by
    simpa [w761997, w197796] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [w761997, den]
  have e₂ : ¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true w197796 := by
    simp [w761997, w197796]
  have e₃ : ¬ w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false w197796 := by
    simp [w761997, w197796]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ?_, congrArg₂ (· * ·) rfl ?_⟩
  · exact ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _)
  rw [w335304, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  congr 1
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [w923613, w761997, w376566, den, w197796]

end w073423

section Roots

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w517687 (c : Bool) : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold w026991
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem w651460 (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S) {κ : Type}
    (q : κ → Polynomial (w433030 𝒞 d₀ d')) (G : MvPolynomial κ ℤ) :
    ((aeval q G).map (w335304 x)).eval ρ = aeval (fun v => ((q v).map (w335304 x)).eval ρ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G₁ G₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X G v h => simp [h]

private theorem w066502 (c : Bool) (x : w300491 p (w121505 𝒞 d₀ d') S)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ((aeval (w650741 c) G).map (w335304 x)).eval ρ = aeval (w322904 c x ρ) G :=
  w651460 x ρ _ G

private theorem w086049 (x : w300491 p (w121505 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x w197796))
    (ρ : WittVector p S)
    (w295639 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).Monic)
    (w795580 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).natDegree = d')
    (w579870 : 0 < d')
    (hρ : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).eval ρ = 0)
    (H : Polynomial (w433030 𝒞 d₀ d'))
    (hN : (aeval x (w146543 (w880696 (w026991 true) d' H))).coeff 0 ≠ 0) :
    ((H.map (w335304 x)).eval ρ).coeff 0 ≠ 0 := by
  obtain ⟨U, -, hU⟩ := w282911 x h₁ h₂ h₃ (w880696 (w026991 true) d' H)
  rw [hU, w655537 _ _ _ (w517687 true)] at hN
  obtain ⟨k, hk⟩ := w302564 _ (H.map (w335304 x)) w295639 w795580 w579870 ρ hρ
  rw [hk, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at hN
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hN)

private theorem w547693 (x : w300491 p (w121505 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x w197796))
    (ρ : WittVector p S)
    (w295639 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).Monic)
    (w795580 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).natDegree = d')
    (w579870 : 0 < d')
    (hρ : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).eval ρ = 0)
    (F : Polynomial (w433030 𝒞 d₀ d'))
    (hF : ∀ k, aeval x (w146543 (w208096 true F k)) = 0) :
    (F.map (w335304 x)).eval ρ = 0 := by
  rw [w303015 _ _ w295639 w795580 w579870 ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨U, hU, hE⟩ := w282911 x h₁ h₂ h₃ (w208096 true F k)
  rw [hF k] at hE
  have h0 : w335304 x ((F %ₘ w026991 true).coeff k) = 0 := (hU.mul_right_eq_zero).mp hE.symm
  rw [← Polynomial.map_modByMonic _ (w517687 true), Polynomial.coeff_map, h0, zero_mul]

end Roots

private theorem w670990 {K ι : Type} [Field K] [Fintype ι] (p g : ℕ) [Fact p.Prime]
    [CharP K p] (B w Q : ι → K) (G : K) (hG : G ≠ 0) (hbz : ∑ f, B f * w f ^ g = G ^ g)
    (w451795 : ∀ f f', w f' ^ (p * g) * Q f = w f ^ (p * g) * Q f') (f₀ : ι) (hf₀ : Q f₀ ≠ 0) :
    ∑ f, B f ^ p * Q f ≠ 0 := by
  intro hsum
  have key : (∑ f, B f ^ p * Q f) * w f₀ ^ (p * g) = (G ^ g) ^ p * Q f₀ := by
    rw [← hbz, sum_pow_char, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mul_comm (Q f), w451795 f f₀]
    ring
  rw [hsum, zero_mul] at key
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hG)) hf₀ key.symm

theorem w785867 : w126689 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ _ P hP R hR x ρ w317217 hunit hsplit hP0 => ?_⟩
  classical
  have hu := isUnit_iff_ne_zero.mp hunit
  simp only [w641284, map_mul, Fintype.prod_bool, aeval_X, WittVector.mul_coeff_zero,
    mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨⟨⟨w103828, h_df⟩, w295636⟩, ⟨⟨_, hA⟩, hG⟩, _⟩, w984532⟩, w262005⟩, _⟩ := hu
  have hu₁ : IsUnit (x (den true)) := WittVector.isUnit_of_coeff_zero_ne_zero _ w103828
  have hu₂ : IsUnit (x (den false)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df
  have hu₃ : IsUnit (x w197796) := WittVector.isUnit_of_coeff_zero_ne_zero _ w295636
  have w394419 : ∀ i, aeval x (w146543 (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i))
      = 0 := fun i => w317217 (Sum.inl (true, i))
  obtain ⟨-, -, w791105⟩ := hR
  rw [w791105 (w080701.w702044 p) x ρ w394419 (isUnit_iff_ne_zero.mpr w103828) hsplit]
  have w295639 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).Monic := by
    rw [hsplit]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have w795580 : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).natDegree = d' := by
    rw [hsplit, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  have w432456 : ∀ σ, ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).eval (ρ σ)
      = 0 := fun σ => by
    rw [hsplit, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  refine mul_ne_zero (pow_ne_zero _ w103828) (Finset.prod_ne_zero_iff.mpr fun σ _ => ?_)
  have w579870 : 0 < d' := Fin.pos σ
  have nz := fun H hN => w086049 x hu₁ hu₂ hu₃ (ρ σ) w295639 w795580 w579870 (w432456 σ) H hN
  have w569478 := fun F hF => w547693 x hu₁ hu₂ hu₃ (ρ σ) w295639 w795580 w579870 (w432456 σ) F hF
  have w117268 := nz _ hA
  rw [Polynomial.map_comp, Polynomial.eval_comp] at w117268
  have w072678 : (w322904 true x (ρ σ) (Sum.inl a₀)).coeff 0 ≠ 0 := nz _ w984532
  have hrel : ∀ G ∈ 𝒞.w526785, aeval (w322904 true x (ρ σ)) G = 0 := fun G hG => by
    have := w569478 _ fun k => w317217 (Sum.inl (true, Sum.inr (Sum.inl (⟨G, hG⟩, k))))
    rwa [w066502] at this
  have w167635 : 𝒞.w884527 (w322904 true x (ρ σ)) := by
    refine ⟨fun G hG => ?_, α, isUnit_iff_ne_zero.mpr ?_⟩
    · have w477261 : Ideal.span (𝒞.w526785 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
        Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
      have hle : Ideal.span (𝒞.w526785 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
          RingHom.ker (aeval (w322904 true x (ρ σ))) :=
        Ideal.span_le.mpr fun G' hG' => RingHom.mem_ker.mpr (hrel G' hG')
      exact RingHom.mem_ker.mp (hle (by rw [w477261]; exact hG))
    · have := nz _ w262005
      rwa [w066502] at this
  have hbz := w569478 _ fun k => w317217 (Sum.inl (true, Sum.inr (Sum.inr k)))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    w066502] at hbz
  have w475557 := congrArg WittVector.constantCoeff hbz
  simp only [map_sub, map_sum, map_mul, map_pow, map_zero, sub_eq_zero] at w475557
  have hG₀ := nz _ hG
  obtain ⟨f₀, hf₀⟩ := hP0 σ
  have w451795 := (hP.2 (w080701.w702044 p) (w322904 true x (ρ σ)) w167635).1
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ w117268) (pow_ne_zero _ ?_)) (pow_ne_zero _ w072678)
  exact w670990 p g _
    (fun f => (aeval (w322904 true x (ρ σ)) (𝒞.W f)).coeff 0) _ _ hG₀ w475557 w451795 f₀ hf₀

end w439130.w611278
