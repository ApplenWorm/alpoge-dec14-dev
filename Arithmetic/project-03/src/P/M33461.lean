module
public import P.M00268
public import P.M90869

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 NumberField Height Module w121505
  w401295

private theorem w639549 {𝒞 : Cone} {d₀ d' g e b a a' k p₁ p₂ : ℕ} {a₀ : 𝒞.θ}
    {α : 𝒞.A} {w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (w477261 : Ideal.span (w083519 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I)
    (hgp : w922907) (hsplit : w029791) (w557215 : w904445)
    (w759487 : w760198) (hnz : w097960)
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → w300491 p (𝒞.θ ⊕ 𝒞.η) (w080701.w702044 p), (∀ j, 𝒞.w884527 (x j)) →
        ∃ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth, 𝒞.w103428 p g e b P ∧
          ∀ j, ∃ f, ev (w080701.w702044 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth, 𝒞.w103428 p g e b P →
        ∀ c : Bool, ∃ R, w972122 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (ζ : w121505 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : w121505 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, v232321 true l → τ l = τ₀) (w242663 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hab : a * b ≤ k) (hka : a' + 2 ≤ k)
    (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : v129527 (w080701.w702044 p) (fun _ : w121505 𝒞 d₀ d' => 2),
      P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧ P ∈ w271546 p _ _ τ (a' * τ₀) ∧
      ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S),
        (∀ j, aeval x (w215657 (d₀ := d₀) (d' := d') w083519 g e a a' j) = 0) →
        IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (w080701.w702044 p) _ x P = ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 2)) * R) := by
  classical
  set x : w300491 p (w121505 𝒞 d₀ d') (w080701.w702044 p) := w664217 p (w080701.w702044 p) ζ with hx
  have w317217 : ∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, w126766, hζ i, Int.cast_zero]
  have hunit : IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, w126766, w622169, isUnit_iff_ne_zero]
    intro h
    exact hM ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p _).mp h)
  have w886061 : (X (den true) : w433030 𝒞 d₀ d') ∣
      w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold w641284
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have w744432 : w146543 (w880696 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (w650741 true) (𝒞.Δ α))) ∣ w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold w641284
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := w980417 w886061 x hunit
    rwa [aeval_X] at this
  have hΔ := w980417 w744432 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (w080701.w702044 p) x hunit
  have w432456 : ∀ σ, ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.w884527 (w322904 true x (ρ σ)) := fun σ =>
    w557215 𝒞 d₀ d' g α p (w080701.w702044 p) x (ρ σ) (fun i => w317217 (Sum.inl (true, i))) hden hΔ
      (w432456 σ)
  obtain ⟨P, w974144, w229202⟩ := hp₁ p (by omega) (fun σ => w322904 true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P w974144 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P w974144 false
  have w929847 : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, w199037 p _ _ (X (v485645 4)) * w199037 p _ _ (X (v485645 3)) * R' +
    w199037 p _ _ (X (v485645 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact w579604 (by linarith) hR.1
  · have h4 := w786542 (p := p) (K := w080701.w702044 p) (v485645 4 : w121505 𝒞 d₀ d')
    have h3 := w786542 (p := p) (K := w080701.w702044 p) (v485645 3 : w121505 𝒞 d₀ d')
    have h5 := w786542 (p := p) (K := w080701.w702044 p) (v485645 5 : w121505 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact w579604 (by linarith)
        (w401295.w294710 (w401295.w294710 h4 h3) hR'.1)
    · exact w579604 (by linarith) (w401295.w294710 h5 hR.1)
  · rw [mul_comm]
    exact w403965 hR.1 hR.2.1 hτ w242663
  · exact hnz 𝒞 d₀ d' g e b a a' a₀ α p hab' P w974144 R hR x ρ w317217 hunit hρ w229202
  · intro S _ _ y hy' hUy
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    have w619238 : ∀ j, aeval y (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
      ((hgp 𝒞 d₀ d' g e a a' a₀ α w083519 w477261).2 p S y hUy).mpr hy'
    have w303391 := w759487 𝒞 d₀ d' g e b a a' a₀ α p hab' P w974144 R R' hR hR' S y w619238 hUy
    have h1 := w619238 (Sum.inr (Sum.inr 1))
    have h2 := w619238 (Sum.inr (Sum.inr 2))
    simp only [w198722, w332275, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have w860464 : (y (v485645 0)).coeff 0 = (y (v485645 2)).coeff 0 * (y (v485645 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (v485645 4)).coeff 0 * (y (v485645 1)).coeff 0 +
        (y (v485645 5)).coeff 0 * (y (v485645 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have w613992 : ((y (v485645 4)).coeff 0) ^ p * ((y (v485645 1)).coeff 0) ^ p +
        ((y (v485645 5)).coeff 0) ^ p * ((y (v485645 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (v485645 0)).coeff 0) ^ p =
        ((y (v485645 2)).coeff 0) ^ p * ((y (v485645 3)).coeff 0) ^ p := by
      rw [w860464, mul_pow]
    simp only [map_mul, map_add, w523075] at w303391 ⊢
    linear_combination (-(ev (w080701.w702044 p) _ y R)) * w613992 +
      ((y (v485645 4)).coeff 0) ^ p * w303391 +
      ((y (v485645 4)).coeff 0) ^ p * (ev (w080701.w702044 p) _ y R') * h0p

private structure w657183 where
  w816432 : ℕ → ℕ
  w149822 : ℕ → ℕ → ℕ → ℕ → ℕ
  w625225 : ℕ → ℕ → ℕ
  w144141 : ℕ → ℕ → ℕ
  w078205 : ℕ → ℕ → ℕ → ℕ
  w465075 : ℕ → ℕ → ℕ
  w131429 : ℕ → ℕ


private def w657183.v440608 (K : w657183) (n : ℕ) : ℕ := K.w816432 n + 1

private def w657183.w657352 (K : w657183) (N d n : ℕ) : ℕ :=
  K.w625225 (N + d) (K.v440608 n)

private def w657183.w341513 (K : w657183) (N d n : ℕ) : ℕ :=
  K.w149822 (N + d) n (K.v440608 n) (K.w657352 N d n) + 1

private def w657183.size (K : w657183) (N d n : ℕ) : ℕ :=
  K.w078205 (N + d) (K.v440608 n) (K.w657352 N d n)

private def w657183.v838020 (K : w657183) (N d n : ℕ) : ℕ :=
  1 + K.v440608 n * N + K.w657352 N d n + 2 + N + K.w144141 (N + d) (K.v440608 n) + K.size N d n +
    K.size N d n * (K.size N d n + 1)

private def w657183.w052853 (K : w657183) (N d n : ℕ) : ℕ :=
  K.v838020 N d n + K.size N d n

private def w657183.w248958 (K : w657183) (N d n : ℕ) : ℕ :=
  64 * K.w341513 N d n * (n + 1) - 1

private def w657183.v088870 (K : w657183) (N d n : ℕ) : ℕ :=
  K.w465075 (K.w052853 N d n) (K.w248958 N d n) +
    4 * (n + 1) * K.w657352 N d n * K.w341513 N d n + 1

private def w657183.bound (K : w657183) (N d n : ℕ) : ℕ :=
  K.w149822 (N + d) n (K.v440608 n) (K.w657352 N d n) +
    N * (N * K.v088870 N d n + K.w131429 N)

private theorem w657183.w931091 (K : w657183)
    (h₁ : Computable K.w816432)
    (hC : Computable (fun x : ℕ × ℕ × ℕ × ℕ => K.w149822 x.1 x.2.1 x.2.2.1 x.2.2.2))
    (ha : Computable₂ K.w625225) (hp : Computable₂ K.w144141)
    (hF : Computable (fun x : ℕ × ℕ × ℕ => K.w078205 x.1 x.2.1 x.2.2))
    (w513829 : Computable₂ K.w465075) (hc : Computable K.w131429) :
    Computable (fun x : ℕ × ℕ × ℕ => K.bound x.1 x.2.1 x.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have cN : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have cd : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have cn : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have cc : ∀ c : ℕ, Computable (fun _ : ℕ × ℕ × ℕ => c) := fun c => Computable.const c
  have w127501 : Computable (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1) := add.comp cN cd
  have cpow : Computable (fun x : ℕ × ℕ × ℕ => K.v440608 x.2.2) := add.comp (h₁.comp cn) (cc 1)
  have w672707 : Computable (fun x : ℕ × ℕ × ℕ => K.w657352 x.1 x.2.1 x.2.2) := ha.comp w127501 cpow
  have w591178 : Computable (fun x : ℕ × ℕ × ℕ =>
      K.w149822 (x.1 + x.2.1) x.2.2 (K.v440608 x.2.2) (K.w657352 x.1 x.2.1 x.2.2)) :=
    hC.comp (w127501.pair (cn.pair (cpow.pair w672707)))
  have w793794 : Computable (fun x : ℕ × ℕ × ℕ => K.w341513 x.1 x.2.1 x.2.2) := add.comp w591178 (cc 1)
  have w224898 : Computable (fun x : ℕ × ℕ × ℕ => K.size x.1 x.2.1 x.2.2) :=
    hF.comp (w127501.pair (cpow.pair w672707))
  have cp : Computable (fun x : ℕ × ℕ × ℕ => K.w144141 (x.1 + x.2.1) (K.v440608 x.2.2)) :=
    hp.comp w127501 cpow
  have w636872 : Computable (fun x : ℕ × ℕ × ℕ => K.v838020 x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (cc 1)
      (mul.comp cpow cN)) w672707) (cc 2)) cN) cp) w224898) (mul.comp w224898 (add.comp w224898 (cc 1)))
  have cls : Computable (fun x : ℕ × ℕ × ℕ => K.w052853 x.1 x.2.1 x.2.2) :=
    add.comp w636872 w224898
  have w052622 : Computable (fun x : ℕ × ℕ × ℕ => K.w248958 x.1 x.2.1 x.2.2) :=
    sub.comp (mul.comp (mul.comp (cc 64) w793794) (add.comp cn (cc 1))) (cc 1)
  have w142938 : Computable (fun x : ℕ × ℕ × ℕ => K.v088870 x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (w513829.comp cls w052622)
      (mul.comp (mul.comp (mul.comp (cc 4) (add.comp cn (cc 1))) w672707) w793794)) (cc 1)
  exact add.comp w591178 (mul.comp cN (add.comp (mul.comp cN w142938) (hc.comp cN)))


private theorem w225661 {c C' J n a J₀ l v : ℝ} (hC' : 0 < C')
    (w632629 : 0 ≤ J) (hn : 0 ≤ n) (ha : 1 ≤ a) (hJ₀ : 0 ≤ J₀)
    (w036682 : v ≤ (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)))
    (w169087 : c * l + a * J / (2 * (n + 1)) ≤ v)
    (w513829 : J₀ + 4 * (n + 1) * c * C' + 1 < J) : False := by
  have hq : 0 < n + 1 := by linarith
  have hJ1 : 0 < J + 1 := by linarith
  have e1 : (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)) = c * (l + C') + (J + 1) / (4 * (n + 1)) := by
    field_simp; ring
  rw [e1] at w036682
  set w := J / (4 * (n + 1)) with hw
  have hA : a * J / (2 * (n + 1)) = 2 * a * w := by rw [hw]; field_simp; ring
  have hB : (J + 1) / (4 * (n + 1)) = w + 1 / (4 * (n + 1)) := by rw [hw]; ring
  rw [hA] at w169087
  rw [hB] at w036682
  have hw0 : 0 ≤ w := div_nonneg w632629 (by positivity)
  have w258490 : 2 * w ≤ 2 * a * w := by
    have := mul_le_mul_of_nonneg_right ha hw0
    linarith
  have h1 : w ≤ c * C' + 1 / (4 * (n + 1)) := by linarith
  have w607588 : J = 4 * (n + 1) * w := by rw [hw]; field_simp
  have hu : 4 * (n + 1) * (1 / (4 * (n + 1))) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n + 1) by positivity)
  have h2 : J ≤ 4 * (n + 1) * (c * C') + 1 := by linarith
  linarith

private theorem w334436 (K : w657183)
    (hJ₀ : w649690 K.w465075)
    (hgp : w922907) (hF : w134858 K.w078205)
    (hsplit : w029791) (w581550 : w710036 K.w625225 K.w144141)
    (w759487 : w760198) (hnz : w097960)
    (w557215 : w904445) (w111155 : w891959 K.w816432 K.w149822)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.w016848 N) (hg : 0 < g) (w469849 : g ≤ N)
    (heN : e ≤ N) (w369194 : b ≤ N) (w114966 : 𝒞.w276765 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0)
    (w513829 : (K.v088870 N d n : ℝ) < logHeight t / finrank ℚ L)
    (w573381 : (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) +
             g * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
             (K.w149822 (N + d) n (K.v440608 n) (K.w657352 N d n) : ℝ) <
      g * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L')) : False := by
  classical
  have w295241 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w899195 : 0 < finrank ℚ L' := Module.finrank_pos
  have w181901 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have w632629 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) w295241.le
  obtain ⟨w083519, q, w477261, hcard, w480907, -, hθ, hη, hΦ, -, hwt, hk₁, hW, hΔ, -⟩ := id hN
  have hN' : 𝒞.w016848 (N + d) := w409475 hN (Nat.le_add_right _ _)
  obtain ⟨ζ, w398118, w106514, w296032, w240852, w462329, w242783⟩ :=
    w111155 𝒞 (N + d) g e d n hN' hg (by omega) (by omega) (by omega) (K.v440608 n)
      (by unfold w657183.v440608; omega) (finrank ℚ L) (finrank ℚ L') (K.w657352 N d n)
      a₀ α L L' rfl rfl hd t y hadj hrel hα ha₀ w573381
  have w240261 : w299498 (w215657 (d₀ := finrank ℚ L) (d' := finrank ℚ L') w083519 g e
        (K.v440608 n) (K.w657352 N d n)) (K.size N d n) ∧
      (w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree ≤
        K.size N d n ∧
      ∀ m, |(w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).coeff m| ≤
        K.size N d n :=
    hF 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e (K.v440608 n) (K.w657352 N d n) a₀ α w083519
      (by omega) (fun G hG => ⟨(w480907 G hG).1.trans (by omega),
        fun m => ((w480907 G hG).2 m).trans (by omega)⟩) (by omega) (by omega) (by omega)
      (by omega) (fun y => (hwt y).trans (by omega))
      (fun f => ⟨(hW f).1.trans (by omega), fun m => ((hW f).2 m).trans (by omega)⟩)
      ((hΔ α).1.trans (by omega)) (fun m => ((hΔ α).2 m).trans (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  have w713276 : ∀ l, (X l : w433030 𝒞 (finrank ℚ L) (finrank ℚ L')) ∣
      w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α → ζ l ≠ 0 := by
    rintro l ⟨c, hc⟩ h0
    apply w106514
    rw [hc, eval_mul, eval_X, h0, zero_mul]
  have hρ := ((hgp 𝒞 (finrank ℚ L) (finrank ℚ L') g e (K.v440608 n) (K.w657352 N d n) a₀ α w083519
    w477261).1 ζ
    (w713276 _ (by unfold w641284; exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (w713276 _ (by unfold w641284; exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (w713276 _ (by unfold w641284; exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _)))).mp w398118
  set J := logHeight t / finrank ℚ L with w094489
  set w189078 : ℝ := (K.w149822 (N + d) n (K.v440608 n) (K.w657352 N d n) : ℝ) with w869670
  set C' : ℝ := (K.w341513 N d n : ℝ) with w886672
  have hC' : C' = w189078 + 1 := by
    rw [w886672, w869670]; simp only [w657183.w341513]; push_cast; ring
  have w800889 : 0 ≤ w189078 := Nat.cast_nonneg _
  have w444656 : 0 < C' := by linarith
  have w406710 : ∀ l, w439130.v023688 (ζ l) ≤ C' * (J + 1) := fun l =>
    (w240852 l).trans (by rw [hC']; nlinarith)
  set J' : ℝ := 16 * C' * (J + 1) with w436032
  have hJ1 : 0 < J + 1 := by linarith
  have w238379 : 0 < J' := by positivity
  set τ₀ : ℝ := (w439130.v023688 (ζ (den true)) + C') / J' with w794852
  have w475746 : τ₀ * J' = w439130.v023688 (ζ (den true)) + C' := div_mul_cancel₀ _ w238379.ne'
  have w080108 := w796135 (ζ (den true))
  have w647906 : 0 ≤ τ₀ := div_nonneg (by linarith) w238379.le
  set τ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℝ :=
    fun l => if v232321 true l then τ₀ else 1 / 8 with w357142
  have hab : K.v440608 n * b ≤ K.v440608 n * N := Nat.mul_le_mul_left _ w369194
  have w413845 : 0 ≤ C' * J := mul_nonneg w444656.le w632629
  have w036682 := hJ₀ (w121505 𝒞 (finrank ℚ L) (finrank ℚ L'))
    (w999851 𝒞 (finrank ℚ L') w083519)
    (w215657 (d₀ := finrank ℚ L) (d' := finrank ℚ L') w083519 g e (K.v440608 n)
      (K.w657352 N d n)) (w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)
    (K.w052853 N d n) (K.v838020 N d n) (K.w248958 N d n)
    (w477143 w240261.1 (Nat.le_add_left _ _)) (w240261.2.1.trans (Nat.le_add_left _ _))
    (fun m => (w240261.2.2 m).trans (by unfold w657183.w052853; omega))
    (by unfold w657183.v838020; omega) (Nat.le_add_right _ _)
    J' ζ τ (v485645 2) (K.w657352 N d n * τ₀)
    (eval ζ (w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)) ?_ ?_ hρ w296032
    (mul_nonneg (Nat.cast_nonneg _) w647906) w106514 dvd_rfl ?_ ?_
  rotate_left
  · have h1 : K.w465075 (K.w052853 N d n) (K.w248958 N d n) ≤
        K.v088870 N d n := by unfold w657183.v088870; omega
    have w860464 : (K.w465075 (K.w052853 N d n) (K.w248958 N d n) : ℝ) ≤
        K.v088870 N d n := by exact_mod_cast h1
    have h2 : J + 1 ≤ J' := by rw [w436032]; nlinarith
    linarith
  · intro l
    by_cases hl : v232321 true l
    · simp only [w357142, hl, ↓reduceIte]
      refine ⟨?_, w647906, ?_⟩
      · rw [w475746]; linarith [w462329 l hl]
      · rw [div_le_iff₀ w238379, w436032]; linarith [w406710 (den true)]
    · simp only [w357142, hl, ↓reduceIte]
      refine ⟨?_, by norm_num, le_rfl⟩
      rw [w436032]; linarith [w406710 l]
  · have hB : 0 ≤ C' * (J + 1) := by positivity
    have w159769 := w591950 (w641284  (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ζ
      _ hB w406710
    have w463900 := w182720
      (w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) (K.size N d n)
      w240261.1.1 w240261.2.1 w240261.2.2
    have w795580 : ((w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree
        : ℝ) ≤ K.size N d n := by exact_mod_cast w240261.2.1
    have w532320 : K.size N d n + K.size N d n * (K.size N d n + 1) ≤ K.v838020 N d n := by
      unfold w657183.v838020; omega
    have hk : (K.size N d n : ℝ) + K.size N d n * (K.size N d n + 1) ≤ K.v838020 N d n := by
      exact_mod_cast w532320
    have w517688 : C' * (J + 1) ≤ J' := by rw [w436032]; nlinarith
    have w577735 : 1 ≤ J' := by rw [w436032]; nlinarith
    have hs0 : (0 : ℝ) ≤ K.size N d n := Nat.cast_nonneg _
    have e1 := mul_le_mul w795580 w517688 hB hs0
    have e2 : (K.size N d n : ℝ) * (K.size N d n + 1) ≤
        K.size N d n * (K.size N d n + 1) * J' := le_mul_of_one_le_right (by positivity) w577735
    have w694113 := mul_le_mul_of_nonneg_right hk w238379.le
    linarith
  · intro p _ hkp w729626
    exact w639549 (a' := K.w657352 N d n) w477261 hgp hsplit w557215 w759487 hnz
      (w057726 w114966 hd w899195)
      (w581550 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e b (K.v440608 n) a₀ (by omega) (by omega)
        (by omega) (by omega) (by omega))
      ζ w398118 τ τ₀ (fun l hl => by simp only [w357142, hl, ↓reduceIte]) w647906
      (k := K.v838020 N d n) (by unfold w657183.v838020; omega)
      (by unfold w657183.v838020; omega)
      (le_trans hab (by unfold w657183.v838020; omega))
      (by unfold w657183.v838020; omega) p hkp w729626
  have hn' : ((K.w248958 N d n : ℕ) : ℝ) + 1 = 64 * C' * (n + 1) := by
    have hpos : 1 ≤ 64 * K.w341513 N d n * (n + 1) := by
      unfold w657183.w341513; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : K.w248958 N d n + 1 = 64 * K.w341513 N d n * (n + 1) := by
      unfold w657183.w248958; omega
    rw [w886672]; exact_mod_cast h
  rw [hn', w247589 w296032] at w036682
  have w194551 : (1 : ℝ) ≤ K.v440608 n := by
    have : 1 ≤ K.v440608 n := by unfold w657183.v440608; omega
    exact_mod_cast this
  have w285666 : (K.v088870 N d n : ℝ) =
      K.w465075 (K.w052853 N d n) (K.w248958 N d n) +
        4 * (n + 1) * K.w657352 N d n * C' + 1 := by
    rw [w886672]; simp only [w657183.v088870]; push_cast; ring
  rw [w285666] at w513829
  exact w225661 w444656 w632629 (Nat.cast_nonneg n) w194551 (Nat.cast_nonneg _) w036682 w242783 w513829

private theorem w370949 (K : w657183) (hJ₀ : w649690 K.w465075)
    (hgp : w922907) (hF : w134858 K.w078205)
    (hsplit : w029791) (w581550 : w710036 K.w625225 K.w144141)
    (w759487 : w760198) (hnz : w097960)
    (w557215 : w904445) (w111155 : w891959 K.w816432 K.w149822)
    (w376529 : w203428 K.w131429)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.w016848 N) (hg : 0 < g) (w469849 : g ≤ N)
    (heN : e ≤ N) (w369194 : b ≤ N) (w114966 : 𝒞.w276765 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0) :
    g * logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' ≤
      (e + 1 / (n + 1 : ℝ)) * logHeight t / finrank ℚ L +
        (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + (K.bound N d n : ℝ)) := by
  classical
  have w295241 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w899195 : 0 < finrank ℚ L' := Module.finrank_pos
  have w181901 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have w632629 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) w295241.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) w295241.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have w388029 : 0 ≤ logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' :=
    div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hbound : ((K.bound N d n : ℕ) : ℝ) =
      (K.w149822 (N + d) n (K.v440608 n) (K.w657352 N d n) : ℝ) +
        N * (N * (K.v088870 N d n : ℝ) + K.w131429 N) := by
    simp only [w657183.bound]; push_cast; ring
  have w819175 : (0 : ℝ) ≤ (K.w149822 (N + d) n (K.v440608 n) (K.w657352 N d n) : ℝ) :=
    Nat.cast_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  by_cases w513829 : logHeight t / finrank ℚ L ≤ K.v088870 N d n
  · have h1 := w376529 𝒞 N hN L L' t y hrel
    rw [mul_div_assoc] at h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w950042, -, -, -⟩ := id hN
    have hk₁ : (𝒞.k₁ : ℝ) ≤ N := by exact_mod_cast w950042
    have w141222 : (g : ℝ) ≤ N := by exact_mod_cast w469849
    have h2 : (𝒞.k₁ : ℝ) * (logHeight t / finrank ℚ L) ≤ N * K.v088870 N d n :=
      mul_le_mul hk₁ w513829 w632629 (Nat.cast_nonneg _)
    have h3 : logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' ≤
        N * K.v088870 N d n + K.w131429 N := by linarith
    have h4 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) /
        finrank ℚ L') ≤ N * (N * K.v088870 N d n + K.w131429 N) :=
      mul_le_mul w141222 h3 w388029 (Nat.cast_nonneg _)
    have h5 : 0 ≤ (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) :=
      mul_nonneg (by positivity) w632629
    have w911673 := mul_nonneg hg0 hdisc
    rw [hbound]
    linarith
  · push Not at w513829
    by_contra w677666
    push Not at w677666
    have h7 : (0 : ℝ) ≤ N * (N * (K.v088870 N d n : ℝ) + K.w131429 N) := by positivity
    rw [hbound] at w677666
    exact w334436 K hJ₀ hgp hF hsplit w581550 w759487 hnz w557215 w111155 hN hg w469849 heN w369194 w114966 hp₀
      L L' hd t y hadj hrel hα ha₀ w513829 (by linarith)

theorem w215714 : w444504 := by
  intro hL hgp hsize hsplit hnorm w759487 hnz w557215 w102971 hgen hcone
  obtain ⟨J₀, w034396, hJ₀⟩ := hL
  obtain ⟨F, hFc, hF⟩ := hsize
  obtain ⟨a', p₀, w712517, w596574, w581550⟩ := hnorm
  obtain ⟨a₁, C, w581758, w190810, w111155⟩ := w102971
  obtain ⟨w609625, w777949, w376529⟩ := hcone
  let K : w657183 := ⟨a₁, C, a', p₀, F, J₀, w609625⟩
  refine ⟨K.bound, K.w931091 w581758 w190810 w712517 w596574 hFc w034396 w777949, ?_⟩
  intro 𝒞 g e b N w860727 hN hg w469849 heN w369194 w114966 d n w181202
  refine hgen 𝒞 g e d _ _ ?_
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  exact w370949 K hJ₀ hgp hF hsplit w581550 w759487 hnz w557215 w111155 w376529 hN hg w469849 heN w369194 w114966 w181202
    L L' hd' t y hadj hrel hα ha₀

end w439130.w611278
