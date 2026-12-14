module
public import P.M83000
public import P.M90376
public import P.M92096
public import P.M03437
public import P.M20874

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w666779

open MvPolynomial w439130.V.w618655 Matrix Finset

section Transfer

variable {ι K S : Type} [Field K] [CommRing S] {w : ι → K} {x : ι → S}

theorem w990617 (hx : w440010 w x) {G H : MvPolynomial ι ℤ} (h : aeval w G = aeval w H) :
    aeval x G = aeval x H := by
  have := hx (G - H) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem w884600 {a : K} (h : a ∈ Subring.closure (Set.range w)) :
    ∃ q : MvPolynomial ι ℤ, aeval w q = a := by
  have h' : a ∈ Algebra.adjoin ℤ (Set.range w) := by rw [Algebra.adjoin_int]; exact h
  rw [Algebra.adjoin_range_eq_range_aeval] at h'
  obtain ⟨q, hq⟩ := h'
  exact ⟨q, hq⟩

theorem w360631 {F : MvPolynomial ι ℤ} (h : w525373 w (aeval w F)) :
    ∃ q : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), w440010 w x → aeval x F * aeval x q = 1 := by
  obtain ⟨q, hq⟩ := w884600 h.2
  refine ⟨q, fun x hx => ?_⟩
  have := w990617 hx (G := F * q) (H := 1) (by rw [map_mul, hq, map_one, mul_inv_cancel₀ h.1])
  simpa using this

end Transfer

theorem w760376 {ι R S n : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (x : ι → S) (M : n → n → MvPolynomial ι R) :
    aeval x (Matrix.of M).det = (Matrix.of fun i j => aeval x (M i j)).det := by
  rw [AlgHom.map_det]; rfl

theorem w988678 {E S : Type} [Fintype E] [DecidableEq E] [CommRing S] {g : ℕ} (fr : Fin g → E) (a : Fin g → S)
    (F : E → S) : ∑ e, (∑ j, if fr j = e then a j else 0) * F e = ∑ j, a j * F (fr j) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem w720109 {K L : Type} [Field K] {g r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g)
    (v : Fin g → L → K) (w573381 : LinearIndependent K v) (M : Fin r → Fin g → K)
    (hM : ∀ i i', M i (σ (.inl i')) = if i = i' then 1 else 0) (c : K) (hc : c ≠ 0) :
    LinearIndependent K fun i l => c * ∑ j, M i j * v j l := by
  rw [Fintype.linearIndependent_iff] at w573381 ⊢
  intro a ha i'
  have hsum : ∀ l, ∑ j, (c * ∑ i, a i * M i j) * v j l = ∑ i, a i * (c * ∑ j, M i j * v j l) := fun l => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ j, (c * ∑ i, a i * M i j) • v j = 0 := by
    funext l
    have := congr_fun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [hsum l, this]
  have h2 := w573381 _ h1 (σ (.inl i'))
  simp only [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

section w673210

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : w303889 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] {w : ι → K} (Λ : w388543 𝓗 σ w τ) {S : Type} [CommRing S] {x : ι → S}

include Λ in
theorem w299522 (hx : w440010 w x) : ∀ G ∈ 𝒞.I, aeval (x ∘ Λ.point) G = 0 := fun G hG => by
  rw [← aeval_rename]
  exact hx _ (by rw [aeval_rename]; exact Λ.relations G hG)

theorem w383707 (hx : w440010 w x) (t : τ) : w303889.v864413 𝒞 (x ∘ Λ.point) (x ∘ Λ.tangent t) := by
  intro G hG
  have := w990617 hx (G := ∑ l, X (Λ.tangent t l) * rename Λ.point (pderiv l G)) (H := 0)
    (by simpa [aeval_rename] using Λ.isTangent t G hG)
  simpa [aeval_rename] using this

theorem w461306 (hx : w440010 w x) {a : 𝒞.θ}
    (w441061 : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.v137121 (w ∘ Λ.point) a (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    (i : Fin r) (t : τ) (e : 𝓗.E) :
    ∑ j, x (Λ.ν i j) * 𝓗.v137121 (x ∘ Λ.point) a (x ∘ Λ.tangent t) (Λ.frame j) e = 0 := by
  have := w990617 hx (G := ∑ j, X (Λ.ν i j) * ∑ c, rename Λ.point (𝓗.R a (Λ.frame j) e c) * X (Λ.tangent t (.inl c)))
    (H := 0) (by simpa [aeval_rename, w303889.v137121] using w441061 i t e)
  simpa [aeval_rename, w303889.v137121] using this

theorem w505179 (hx : w440010 w x) {i : ι} {n : ℤ} (h : w i = n) : x i = n := by
  simpa using w990617 hx (G := X i) (H := C n) (by simpa using h)

theorem w381316 (hx : w440010 w x) (i i' : Fin r) : x (Λ.ν i (σ (.inl i'))) = if i = i' then 1 else 0 := by
  have h := Λ.split i i'
  split_ifs at h ⊢
  · exact_mod_cast w505179 hx (n := 1) (by simpa using h)
  · exact_mod_cast w505179 hx (n := 0) (by simpa using h)

theorem w814840 (hx : w440010 w x) (q : (Fin g → 𝓗.E) × 𝒞.Φ) :
    x (Λ.target q) = aeval (x ∘ Λ.point) (𝓗.D q.1 * 𝒞.W q.2 ^ r) := by
  rw [← aeval_rename]
  simpa using w990617 hx (G := X (Λ.target q)) (H := rename Λ.point (𝓗.D q.1 * 𝒞.W q.2 ^ r))
    (by simpa [aeval_rename] using Λ.target_eq q)

theorem w613664 (hx : w440010 w x) (I : Fin k → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ k * x (Λ.u I) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => Sum.elim (fun i => x ∘ Λ.ν i)
        (fun i => 𝓗.v412643 (x ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S), aeval y ((rename Λ.point (𝓗.D Λ.frame)) ^ k * X (Λ.u I)) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ k * y (Λ.u I) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i j => X (Λ.ν i j))
        (fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (I i)))) i (σ j)).det) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i => y ∘ Λ.ν i)
        (fun i => 𝓗.v412643 (y ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, w760376, aeval_rename]
    congr 2
    ext i j
    rcases i with i | i <;> simp [aeval_rename, w303889.v412643]
  rw [← (key x).1, ← (key x).2]
  exact w990617 hx (by rw [(key w).1, (key w).2]; exact Λ.u_eq I)

end w673210

section w636955

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : w303889 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] [Fintype τ] {w : ι → K} (Λ : w388543 𝓗 σ w τ) {p : ℕ} [Fact p.Prime]

theorem w949374 [CharZero K] (hL : 𝓗.v602443) (hopen : 𝓗.v606273 (w ∘ Λ.point)) {S : Type} [CommRing S] {x : ι → S}
    (hx : w440010 w x) (E : Fin g → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (x ∘ Λ.point) (𝓗.D E) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => 𝓗.v412643 (x ∘ Λ.point) Λ.frame (E i) j).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S),
      aeval y (rename Λ.point (𝓗.D Λ.frame) ^ g * rename Λ.point (𝓗.D E)) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (y ∘ Λ.point) (𝓗.D E) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) *
        (Matrix.of fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (E i)))).det) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => 𝓗.v412643 (y ∘ Λ.point) Λ.frame (E i) j).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, w760376, aeval_rename]
    simp [aeval_rename, w303889.v412643]
  rw [← (key x).1, ← (key x).2]
  exact w990617 hx (by rw [(key w).1, (key w).2]; exact (hL K _ hopen).1 Λ.frame E)

theorem w022367 {S : Type} [Field S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hδ : w477103 p (w364882.v064536 w) x δ) :
    w477103 p 𝒞.I (x ∘ Λ.point) fun G => δ (rename Λ.point G) := by
  refine ⟨?_, fun G hG => hδ.2 _ ?_⟩
  · have h := hδ.1.comp (rename Λ.point : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ι ℤ).toRingHom
    have e : (aeval (x ∘ Λ.point) : MvPolynomial _ ℤ →ₐ[ℤ] S).toRingHom =
        (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.comp (rename Λ.point).toRingHom :=
      RingHom.ext fun G => by simp [aeval_rename]
    rw [e]
    exact h
  · show aeval w (rename Λ.point G) = 0
    rw [aeval_rename]
    exact Λ.relations G hG

def row (P : 𝓗.w109972 (w357961.w080701.w702044 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (w788937 : MvPolynomial ι ℤ) (f₀ : 𝒞.Φ)
    (l : P.Label) (i : Fin r) : MvPolynomial ι (w357961.w080701.w702044 p) :=
  MvPolynomial.map (algebraMap ℤ _) w788937 ^ p * ∑ j, X (Λ.ν i j) ^ p * (rename Λ.point (P.const l f₀ (Λ.frame j)) +
    ∑ c, rename Λ.point (P.lin l f₀ (Λ.frame j) c) * MvPolynomial.map (algebraMap ℤ _) (ξ c))

theorem w169543 (P : 𝓗.w109972 (w357961.w080701.w702044 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (w788937 : MvPolynomial ι ℤ)
    (f₀ : 𝒞.Φ) (l : P.Label) (i : Fin r) {S : Type} [CommRing S] [Algebra (w357961.w080701.w702044 p) S] (x : ι → S) :
    aeval x (row Λ P ξ w788937 f₀ l i) = aeval x w788937 ^ p *
      ∑ j, x (Λ.ν i j) ^ p * P.v080867 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) := by
  simp [row, w303889.w109972.v080867, aeval_rename, aeval_map_algebraMap]

theorem w204523 (P : 𝓗.w109972 (w357961.w080701.w702044 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (f₀ : 𝒞.Φ) {a₀ : 𝒞.θ}
    (w441061 : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.v137121 (w ∘ Λ.point) a₀ (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    {S : Type} [Field S] [Algebra (w357961.w080701.w702044 p) S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hx : w440010 w x) (w451795 : P.w431858 p (x ∘ Λ.point))
    (hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)))
    (hξ : ∀ c, δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p)
    (l : P.Label) (i : Fin r) :
    ∑ j, x (Λ.ν i j) ^ p * P.v080867 (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) =
      ∑ j, x (Λ.ν i j) ^ p * P.v080867 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ (Λ.frame j) := by
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (w357961.w080701.w702044 p) S).injective p
  have w947021 : ∀ t, ∑ j, x (Λ.ν i j) ^ p *
      ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    intro t
    have h := w451795.flat (x ∘ Λ.tangent t) (w383707 Λ hx t) a₀ f₀ Λ.frame hu
      (fun e => ∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0)
      (fun e' => by rw [w988678]; exact w461306 Λ hx w441061 i t e') l
    have hz : ∀ e, (∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0) ^ p =
        ∑ j, if Λ.frame j = e then x (Λ.ν i j) ^ p else 0 := fun e => by
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun j _ => by
        split_ifs
        · rfl
        · exact zero_pow (Fact.out : p.Prime).ne_zero
    simp only [hz, mul_assoc, ← Finset.mul_sum] at h
    rw [w988678] at h
    exact h
  have w579418 : ∑ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    have e : ∀ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p =
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * (x (Λ.ν i j) ^ p *
          ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p) := fun j => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, w947021]
  rw [show (fun c => δ (X (Λ.point (.inl c)))) = fun c => aeval x (ξ c) +
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p from funext hξ]
  simp only [w303889.w109972.v080867, mul_add, Finset.sum_add_distrib]
  rw [w579418, add_zero]

end w636955

theorem w501227 (hB : w539977) {S : Type} [Field S] (O : ValuationSubring S) {r k g : ℕ}
    (σ : Fin r ⊕ Fin k ≃ Fin g) {w084172 w213904 : Type} (p : ℕ) [Fact p.Prime] [CharP S p] (V w385731 : w084172 → w213904 → S)
    (fr E : Fin g → w213904) (nu : Fin r → Fin g → S) (coord : w213904 → Fin g → S) (U : (Fin k → w213904) → S)
    (W₀ w696482 w236689 D₀ w770960 w939101 T β : S) (col : Fin r → w084172) (w392597 : Fin r → Fin r → S)
    (hW : W₀ * w236689 = 1) (hD : D₀ * w770960 = 1) (w168253 : ∀ l e, w696482 ^ p * V l e = W₀ ^ p * w385731 l e)
    (hR : ∀ i i', w392597 i i' = w236689 ^ p * ∑ j, nu i j ^ p * V (col i') (fr j))
    (w934817 : ∀ l e, D₀ ^ p * w385731 l e = ∑ j, coord e j ^ p * w385731 l (fr j))
    (w700477 : ∀ l e, O.valuation (w385731 l e) ≤ O.valuation β)
    (w451795 : D₀ ^ g * w939101 = D₀ * (Matrix.of fun i j => coord (E i) j).det)
    (hu : ∀ I, D₀ ^ k * U I = D₀ * (Matrix.of fun i j => Sum.elim nu (fun i => coord (I i)) i (σ j)).det)
    (hT : T = w939101 * w696482 ^ r) :
    ∃ I : Fin k → w213904, O.valuation ((Matrix.of w392597).det * T ^ p) ≤ O.valuation (U I ^ p * β ^ r) := by
  have hWp : (W₀ * w236689) ^ p = 1 := by rw [hW, one_pow]
  have w238492 : (D₀ * w770960) ^ p = 1 := by rw [hD, one_pow]
  have w105040 : (D₀ * w770960) ^ g = 1 := by rw [hD, one_pow]
  have w732115 : (D₀ * w770960) ^ k = 1 := by rw [hD, one_pow]
  have w652731 : ∀ l e, w236689 ^ p * w696482 ^ p * V l e = w385731 l e := fun l e => by
    linear_combination w236689 ^ p * w168253 l e + w385731 l e * hWp
  have frob : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : n → n → S),
      (Matrix.of fun i j => M i j ^ p).det = (Matrix.of M).det ^ p := fun M => by
    calc (Matrix.of fun i j => M i j ^ p).det = ((frobenius S p).mapMatrix (Matrix.of M)).det := by
          congr 1
      _ = frobenius S p (Matrix.of M).det := (RingHom.map_det _ _).symm
      _ = _ := frobenius_def _ _
  let A : Fin r → Fin g → S := fun i j => w385731 (col i) (fr j)
  let ν' : Fin r → Fin g → S := fun i j => nu i j ^ p
  let h : Fin g → Fin g → S := fun j' j => (w770960 * coord (E j') j) ^ p
  have w318764 : ∀ i e, A i ⬝ᵥ h e = w385731 (col i) (E e) := by
    intro i e
    simp only [A, h, dotProduct, mul_pow]
    have := w934817 (col i) (E e)
    calc ∑ j, w385731 (col i) (fr j) * (w770960 ^ p * coord (E e) j ^ p) =
          w770960 ^ p * ∑ j, coord (E e) j ^ p * w385731 (col i) (fr j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = w385731 (col i) (E e) := by rw [← this]; linear_combination w385731 (col i) (E e) * w238492
  obtain ⟨E₂, w463963⟩ := hB S O r k g σ ν' A h β fun i e => by rw [w318764]; exact w700477 _ _
  refine ⟨E ∘ E₂, ?_⟩
  have w516716 : (Matrix.of h).det = (w770960 * w939101) ^ p := by
    rw [show Matrix.of h = Matrix.of fun j' j => (w770960 * coord (E j') j) ^ p from rfl, frob]
    congr 1
    have := det_mul_column (fun _ : Fin g => w770960) (Matrix.of fun i j => coord (E i) j)
    simp only [of_apply] at this
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linear_combination (-w770960 ^ (g + 1)) * w451795 - w770960 ^ g * (Matrix.of fun i j => coord (E i) j).det * hD +
      w770960 * w939101 * w105040
  have w263493 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det = (w770960 * U (E ∘ E₂)) ^ p := by
    have e1 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)) = Matrix.of fun i j =>
        (Sum.elim (fun _ => (1 : S)) (fun _ => w770960) i *
          Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)) ^ p := by
      ext i j; rcases i with i | i <;> simp [ν', h]
    rw [e1, frob]
    congr 1
    have := det_mul_column (Sum.elim (fun _ => (1 : S)) (fun _ : Fin k => w770960))
      (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j))
    simp only [of_apply] at this
    rw [this, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (-w770960 ^ (k + 1)) * hu (E ∘ E₂) -
      w770960 ^ k * (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)).det * hD +
      w770960 * U (E ∘ E₂) * w732115
  have hN : (w696482 ^ p) ^ r * (Matrix.of w392597).det = (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det := by
    rw [← det_transpose (Matrix.of fun i i' => A i ⬝ᵥ ν' i')]
    have := det_mul_column (fun _ : Fin r => w696482 ^ p) (Matrix.of w392597)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext i i'
    simp only [of_apply, transpose_apply, hR, A, ν', dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← w652731]; ring
  have lhs : (Matrix.of w392597).det * T ^ p =
      D₀ ^ p * ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det) := by
    rw [w516716, ← hN, hT]
    linear_combination (-((w696482 ^ p) ^ r * (Matrix.of w392597).det * w939101 ^ p)) * w238492
  have rhs : U (E ∘ E₂) ^ p * β ^ r =
      D₀ ^ p * (β ^ r * (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det) := by
    rw [w263493]
    linear_combination (-(U (E ∘ E₂) ^ p * β ^ r)) * w238492
  rw [lhs, rhs, map_mul, map_mul]
  exact mul_le_mul' le_rfl w463963

theorem w708520 (hA : w735769) (hB : w539977) (hK : w915547) (hC : w631948)
    (hM : v730844) (hN : w729584) : w397952 := by
  intro w513829 𝒞 g r k b s 𝓗 σ ι K τ _ _ _ _ w Λ hL hcol p _ hp d z hz
  obtain ⟨P, hwt, w947525, hrank⟩ := hcol p hp
  obtain ⟨ξ, hξ⟩ := hA w513829 𝒞 g r k 𝓗 σ ι K τ w Λ p
  obtain ⟨a₀, ha₀, w441061⟩ := Λ.kernel
  obtain ⟨α, f₀, hunit⟩ := Λ.units
  rw [← aeval_rename] at hunit
  obtain ⟨q, hq⟩ := w360631 hunit
  have hq' : ∀ {S : Type} [CommRing S] (x : ι → S), w440010 w x →
      aeval (x ∘ Λ.point) (𝓗.U α) * aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval x q = 1 := by
    intro S _ x hx
    have h := hq x hx
    simp only [map_mul, aeval_rename] at h
    exact h
  obtain ⟨w788937, hW⟩ : ∃ w847231 : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), w440010 w x →
      aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval x w847231 = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝓗.D Λ.frame) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  obtain ⟨w367326, hD⟩ : ∃ w385141 : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), w440010 w x →
      aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x w385141 = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝒞.W f₀) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  have hopen : ∀ {S : Type} [CommRing S] (x : ι → S), w440010 w x → 𝓗.v606273 (x ∘ Λ.point) := by
    intro S _ x hx
    exact ⟨w299522 Λ hx, α, IsUnit.of_mul_eq_one
      (aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x q)
      (by linear_combination hq' x hx)⟩
  have w086865 : 𝓗.v606273 (w ∘ Λ.point) := hopen w fun _ h => h
  have w713276 : ∀ j, aeval (z j ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame) ≠ 0 := by
    intro j h0
    have h1 := hq' (z j) (hz j)
    rw [map_mul] at h0
    have h2 : aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j ∘ Λ.point) (𝒞.W f₀) * aeval (z j ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval (z j) q = 0 := by
      linear_combination (aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j) q) * h0
    exact one_ne_zero (h1.symm.trans h2)
  have hli : ∀ j, LinearIndependent (w357961.w080701.w702044 p) fun i l => aeval (z j) (row Λ P ξ w788937 f₀ l i) := by
    intro j
    have h := w720109 σ _
      (hrank (z j ∘ Λ.point) (hopen _ (hz j)) f₀ Λ.frame (w713276 j) fun c => aeval (z j) (ξ c))
      (fun i j' => z j (Λ.ν i j') ^ p)
      (fun i i' => by
        simp only [w381316 Λ (hz j)]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
      (aeval (z j) w788937 ^ p) (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (hW (z j) (hz j))))
    convert h using 1
    funext i l
    exact w169543 Λ P ξ w788937 f₀ l i (z j)
  choose col hcol using fun j => hN _ _ r _ (hli j)
  have heval : ∀ j (F : MvPolynomial ι (w357961.w080701.w702044 p)), eval (z j) F = aeval (z j) F := fun j F => rfl
  obtain ⟨lam, w605702⟩ := hM _ ι d (fun j => (Matrix.of fun i i' => row Λ P ξ w788937 f₀ (col j i') i).det) z
    fun j => by rw [heval, w760376]; exact hcol j
  refine ⟨∑ j', C (lam j') * (Matrix.of fun i i' => row Λ P ξ w788937 f₀ (col j' i') i).det,
    fun j => by rw [← heval]; exact w605702 j, ?_⟩
  intro S _ _ O x δ a hx hδ hint w150603
  obtain ⟨E, f⟩ := w150603
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (w357961.w080701.w702044 p) S).injective p
  have w560890 := w022367 Λ hδ
  have w451795 := w947525 S (x ∘ Λ.point) (hopen x hx)
  have w080462 := hξ S x δ (CharP.cast_eq_zero S p) hx hδ
  have hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)) := by
    rw [w505179 hx (n := 1) (by simpa using ha₀)]
    refine IsUnit.of_mul_eq_one (aeval (x ∘ Λ.point) (𝓗.U α) * aeval x q) ?_
    simp only [map_mul, Int.cast_one, one_mul]
    linear_combination hq' x hx
  have w700477 := hC 𝒞 g 𝓗 b p P hwt S O (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) a (w299522 Λ hx)
    w451795.euler hint
  have key : ∀ j, ∃ I : Fin k → 𝓗.E, O.valuation
      ((Matrix.of fun i i' => aeval x (row Λ P ξ w788937 f₀ (col j i') i)).det * x (Λ.target (E, f)) ^ p) ≤
      O.valuation (x (Λ.u I) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) := fun j =>
    w501227 hB O σ p
      (fun l e => P.v080867 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ e)
      (fun l e => P.v080867 (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f e)
      Λ.frame E (fun i j => x (Λ.ν i j)) (𝓗.v412643 (x ∘ Λ.point) Λ.frame) (fun I => x (Λ.u I))
      (aeval (x ∘ Λ.point) (𝒞.W f₀)) (aeval (x ∘ Λ.point) (𝒞.W f)) (aeval x w788937)
      (aeval (x ∘ Λ.point) (𝓗.D Λ.frame)) (aeval x w367326) (aeval (x ∘ Λ.point) (𝓗.D E)) (x (Λ.target (E, f)))
      (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) (col j)
      (fun i i' => aeval x (row Λ P ξ w788937 f₀ (col j i') i)) (hW x hx) (hD x hx)
      (fun l e => by simpa only [rename_X] using w451795.cross _ w560890 l f₀ f e)
      (fun i i' => by rw [w169543, w204523 Λ P ξ f₀ w441061 hx w451795 hu w080462])
      (fun l e => w451795.cramer _ l f e Λ.frame) (fun l e => w700477 l f e) (w949374 Λ hL w086865 hx E)
      (w613664 Λ hx) (by rw [w814840 Λ hx]; simp)
  choose I hI using key
  have hβ : (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r =
      x (Λ.point (.inl a)) ^ (p * (r * (𝒞.k₁ + 1)) + r * b) := by
    rw [← pow_mul]; congr 1; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨Λ.frame ∘ σ ∘ .inr, by simp⟩
  · obtain ⟨j₀, -, w095346⟩ := Finset.exists_max_image Finset.univ
      (fun j => O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine ⟨I j₀, ?_⟩
    simp only [Function.comp_apply, ← hβ]
    rw [map_sum, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul (aeval x), aeval_C, mul_assoc, Valuation.map_mul, w760376]
    calc _ ≤ 1 * O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) :=
          mul_le_mul' (hK p S O (lam j)) (hI j)
      _ ≤ _ := by rw [one_mul]; exact w095346 j (Finset.mem_univ _)

end w439130.w611278.w960669.w666779

namespace w439130.w611278.w960669

public theorem w743178 : w397952 :=
  w666779.w708520 w666779.w048753 w666779.w536089 w666779.w298654
    w666779.w738623 w666779.w516077 w666779.w080888

end w439130.w611278.w960669
