module
public import P.M67012
public import P.M16609
public import P.M78791

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707
open MvPolynomial w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.w618655.w450958
open Fintype (card)
open scoped Matrix

namespace w470080

theorem w932788 {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

def w123417 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem w461826 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (w123417 k f).coeff n = pderiv k (f.coeff n) := by
  simp only [w123417, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem w069882 {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : w596923 g f) : w596923 g' f :=
  ⟨hf.1.trans hg, fun k => w586498 hg (hf.2 k)⟩

omit [Fintype γ] in
theorem w731221 {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : w596923 g f)
    (k : γ ⊕ Fin s) : w596923 (2 * g) (w123417 k f) := by
  refine ⟨?_, fun n => by rw [w461826]; exact w954167 (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [w461826, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem w815197 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact w996726 hP (w480969 hQ)

def w136368 (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (w123417 k (𝒮.A l) * 𝒮.B - w123417 k 𝒮.B * 𝒮.A l) -
    w123417 k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def v198511 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  w930919 c t ϑ (𝒮.A l) * w930919 c t ϑ 𝒮.B * w930919 c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem v137001 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.v703907 c t ϑ)
    (l : σ ⊕ Fin r) : v198511 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, w734129⟩ := hreg
  have h := div_ne_zero_iff.1 (w734129 l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem w372359 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.v703907 c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ w l = (∑ k, w k * w930919 c t ϑ (w136368 𝒮 k l)) / v198511 𝒮 c t ϑ l := by
  obtain ⟨-, hW, w734129⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (w734129 l)
  rw [w064093.w059715, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [w064093.w465624, w136368, v198511, w930919, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    w123417] at hA hB hW ⊢
  field_simp
  ring

def w836529 {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * w930919 c t ϑ (w136368 𝒮 (.inl k) (.inl i)))
    fun j => w930919 c t ϑ (w136368 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem w240436 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.v703907 c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.w481404 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (w836529 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / v198511 𝒮 c t ϑ (.inl i) := by
  rw [w372359 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, w836529, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem w528807 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.v703907 c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.v862333 c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((w836529 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := v137001 𝒮 hreg
  constructor
  · intro w477261
    choose y y' hy using fun i' => w477261 (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have w126389 : w836529 𝒮 c t ϑ z * R = Matrix.diagonal fun i => v198511 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [w240436 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (w836529 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have w557112 : (w836529 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [w126389, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra w264725
    push Not at w264725
    apply w557112
    rw [← Matrix.det_transpose, Matrix.transpose_mul, w932788]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, w264725 J, mul_zero]
  · rintro ⟨J, w513829⟩ v
    set P := (w836529 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * v198511 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : w836529 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * v198511 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 w513829), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [w240436 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def v493246 (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (w136368 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (w136368 𝒮 (.inr j) (.inl i)))

def w976284 {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => v493246 𝒮 n i (J j)).det

theorem w177737 {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    w930919 (Sum.elim c fun p => z p.1 p.2) t ϑ (w976284 𝒮 J) = ((w836529 𝒮 c t ϑ z).submatrix id J).det := by
  rw [w976284, w233111.w271138.w950333, AlgHom.map_det]
  congr 1
  ext i j
  have w573381 : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [v493246, w836529, aeval_rename, w573381, w233111.w271138.w251881]

theorem w830596 {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : w596923 g f) : w596923 g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact w903527 (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem w406611 {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.v074912 ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : v992012 (12 * g + 5) ((optionEquivLeft ℤ _).symm (w136368 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have w347990 : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), w596923 (2 * g) f →
      v992012 (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    w586498 (by omega) (w233111.w271138.w986268 hf)
  have w163277 := w347990 _ (w233111.w271138.w008342 hW)
  have w143579 := w347990 _ (w233111.w271138.w008342 (hA l))
  have w600512 := w347990 _ (w233111.w271138.w008342 hB)
  have w074345 := w347990 _ (w731221 hW k)
  have w976842 := w347990 _ (w731221 (hA l) k)
  have w892758 := w347990 _ (w731221 hB k)
  have hA' := w347990 _ (w069882 (by omega) (hA l))
  have hB' := w347990 _ (w069882 (by omega) hB)
  rw [w136368]
  simp only [map_sub, map_mul]
  exact w586498 (by omega) (w815197 (w248387 w163277 (w815197 (w248387 w976842 hB') (w248387 w892758 hA')))
    (w248387 w074345 (w815197 (w248387 w143579 hB') (w248387 w600512 hA'))))

theorem w082638 {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.v074912 ρ g)
    (J : σ → Fin n ⊕ Fin s) : w596923 (card σ * (13 * g + 6 + card σ)) (w976284 𝒮 J) := by
  refine w670129 (w975226 _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine w586498 ?_ (w418337 Finset.univ _ fun k _ =>
      w248387 (w721313 _) (w903527 (w406611 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact w586498 (by omega) (w903527 (w406611 𝒮 hsize _ _) _)

def w809924 {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem w930853 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (w021680 c t).comp (w809924 z) = w021680 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [w809924, w021680]) fun i => ?_
  rcases i with (k | p) | j <;> simp [w809924, w021680]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem w673992 {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = w930919 c t Θ W := by
  unfold w930919
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [w021680]) fun i => ?_
  rcases i with k | j <;> simp [w021680]

omit [Fintype γ] in
theorem w533234 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (w159613 : w972680.v896987 c t Θ W) :
    w972680.v896987 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf w432456 k
  have hcomp := w930853 z c t
  have h1 := w159613 (f.map (w809924 z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [w930919, Polynomial.eval₂_map, hcomp]; exact w432456) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem w233877 {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (w432456 : w930919 (algebraMap ℚ K ∘ c) T Θ W = 0)
    (w159613 : w972680.v896987 (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {w741417 : E}
    (w783065 : w930919 (algebraMap ℚ E ∘ c) t₀ w741417 W = 0) (hf₀ : w930919 (algebraMap ℚ E ∘ c) t₀ w741417 f ≠ 0) :
    w930919 (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have w157548 := Polynomial.modByMonic_add_div f W
  have hR : w930919 (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (w930919 (algebraMap ℚ K ∘ c) T Θ) w157548
    simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 w432456 hf ⊢
    rw [w432456, hf, zero_mul, add_zero] at h1
    exact h1
  have w577065 : w094771 (w972680.v064536 c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have w639332 : ∀ k, w021680 (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    w233111.w271138.w385182 c T hT _ t₀ w577065
      (w159613 _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : w930919 (algebraMap ℚ E ∘ c) t₀ w741417 (f %ₘ W) = 0 := by
    unfold w930919
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [w639332 k, zero_mul]
  apply hf₀
  have h2 := congrArg (w930919 (algebraMap ℚ E ∘ c) t₀ w741417) w157548
  simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 w783065 hRE ⊢
  rw [← h2, hRE, w783065, zero_mul, add_zero]

theorem w698749 {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ w522146 a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have w004267 : (a + g + 2) ^ 9 ≤ w522146 a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ w522146 a g := hsplit ▸ w004267

theorem w324033 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have w547274 : ∀ b, b ≤ G b := fun b => by
    have := w233111.w271138.w010388 hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((w547274 g).trans (w547274 (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end w470080

open w470080 in
theorem w054404 : w265695 := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT w432456 w159613 E _ _ z t₀ w741417 h hz
    w093338 w669670
  set w430135 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with w645461
  have w428092 : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ w430135 =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [w645461, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, w513829⟩ := (w528807 𝒮 w093338 _).1 w669670
  have hE : w930919 (algebraMap ℚ E ∘ w430135) t₀ w741417 (w976284 𝒮 J) ≠ 0 := by
    rw [w428092 E]
    exact (w177737 𝒮 _ (fun b k => (z b k : E)) t₀ w741417 J).trans_ne w513829
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have w880090 : w930919 (algebraMap ℚ K ∘ w430135) T Θ W' = 0 := by
    rw [w428092 K, w673992]
    exact w432456
  have w803201 : w972680.v896987 (algebraMap ℚ K ∘ w430135) T Θ W' := by
    rw [w428092 K]
    exact w533234 z 𝒮.monic w159613
  have w445303 : w930919 (algebraMap ℚ E ∘ w430135) t₀ w741417 W' = 0 := by
    rw [w428092 E, w673992]
    exact w093338.1
  have hK := w233877 w430135 (w976284 𝒮 J) (𝒮.monic.map _) hT w880090 w803201 w445303 hE
  have w350180 := w698749 (g := g) (show card σ ≤ a by omega)
  have w048693 := hG.2 g
  have hγ := hsize.1
  have w179552 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have w703229 : w596923 (G g) W' := w069882 (by nlinarith) (w830596 _ hsize.2.1)
  have hfb : w596923 (G g) (w976284 𝒮 J) := w069882 (by omega) (w082638 𝒮 hsize J)
  have w837062 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (w430135 k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have w447747 : w930919 w430135 t ϑ W' = 0 := by
    rw [w645461, w673992]
    exact hreg.1
  rcases hnorm _ s (G g) W' (w976284 𝒮 J) w430135 (H + |h|) K T Θ t ϑ w179552 (𝒮.monic.map _) w703229 hfb w837062 hc' hT w880090
    w803201 hK w447747 with hrel | w713276
  · left
    obtain ⟨P, hP, w795580, w639332, w000881⟩ := hrel
    have w571671 := w324033 hG g
    refine ⟨P, hP, w795580.trans w571671, fun α => (w639332 α).trans ?_, w000881⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w571671) (by linarith)
  · right
    exact (w528807 𝒮 hreg _).2 ⟨J, (w177737 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne w713276⟩

end w439130.v262029.w988133.v645707
