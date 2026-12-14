module
public import P.M51870
public import P.M80431
public import P.M34917

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

section w738162

variable {α R : Type} [Fintype α] [CommRing R] {c : ℕ}

private abbrev v167553 (n : ℕ) : Type := {p : Fin (n + 1) × Fin n // (p.1 : ℕ) + p.2 ≤ n}

private def w444146 (l : α → Fin (c + 1)) : MvPolynomial α R :=
  ∑ a, MvPolynomial.C ((l a : ℕ) : R) * MvPolynomial.X a

private def w544690 (la : Fin 3 → α → Fin (c + 1)) (n : ℕ) (p : v167553 n) : MvPolynomial α R :=
  w444146 (la 1) ^ (p.1.1 : ℕ) * w444146 (la 2) ^ (p.1.2 : ℕ) * w444146 (la 0) ^ (n - p.1.1 - p.1.2)

private def w960498 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) : MvPolynomial α R :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    MvPolynomial.C ((q.coeff j).coeff i) * w444146 (la 1) ^ i * w444146 (la 2) ^ j * w444146 (la 0) ^ (d - i - j)

private def w103290 {n : ℕ} (f : v167553 n → R) : R[X][Y] :=
  ∑ p, C (C (f p) * X ^ (p.1.1 : ℕ)) * Y ^ (p.1.2 : ℕ)

private theorem w297057 (l : α → Fin (c + 1)) :
    (w444146 l : MvPolynomial α R).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (MvPolynomial.isHomogeneous_C α ((l a : ℕ) : R)).mul (MvPolynomial.isHomogeneous_X R a)

private theorem w081044 (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : v167553 n) :
    (w544690 la n p : MvPolynomial α R).IsHomogeneous n := by
  have h := (((w297057 (R := R) (la 1)).pow p.1.1).mul
    ((w297057 (la 2)).pow p.1.2)).mul ((w297057 (la 0)).pow (n - p.1.1 - p.1.2))
  rwa [show 1 * (p.1.1 : ℕ) + 1 * p.1.2 + 1 * (n - p.1.1 - p.1.2) = n by have := p.2; omega] at h

private theorem w455780 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    (w960498 la d q).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => by
    have h := (((MvPolynomial.isHomogeneous_C α ((q.coeff j).coeff i)).mul
      ((w297057 (R := R) (la 1)).pow i)).mul ((w297057 (la 2)).pow j)).mul
        ((w297057 (la 0)).pow (d - i - j))
    rw [Finset.mem_range] at hi hj
    rwa [show 0 + 1 * i + 1 * j + 1 * (d - i - j) = d by omega] at h

private theorem w908394 {n : ℕ} (f : v167553 n → R) : (w103290 f).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mem_degreeLT, C_mul_X_pow_eq_monomial]
  exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

private theorem w685250 {n : ℕ} (f : v167553 n → R) : w856334 n (w103290 f) :=
  w856334.v078602 _ fun p _ => ((w030161 (natDegree_C_mul_X_pow_le _ _)).mul (w914944.pow _)).mono
    (by have := p.2; simp only [mul_one]; omega)

private theorem w088309 (n : ℕ) : w856334 n (Y ^ n : R[X][Y]) :=
  ((w914944 (R := R)).pow n).mono (by simp)

private theorem w189309 {S : Type} [CommRing S] (φ : R →+* S) {n : ℕ} (f : v167553 n → R) :
    (w103290 f).map (mapRingHom φ) = w103290 (φ ∘ f) := by
  simp [w103290, Polynomial.map_sum]

variable {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']

private theorem w930388 (φ : R →+* F') (e : α → K') (l : α → Fin (c + 1)) :
    MvPolynomial.aeval e ((w444146 l : MvPolynomial α R).map φ) = w807636 e l := by
  simp [w444146, w807636]

private theorem w405648 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : v167553 n) :
    MvPolynomial.aeval e ((w544690 la n p : MvPolynomial α R).map φ) =
      w816767 e la 1 ^ (p.1.1 : ℕ) * w816767 e la 2 ^ (p.1.2 : ℕ) * w816767 e la 0 ^ (n - p.1.1 - p.1.2) := by
  simp [w544690, w930388, w816767]

private theorem w581990 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    MvPolynomial.aeval e ((w960498 la d q).map φ) =
      w853463 d (q.map (mapRingHom φ)) (w816767 e la 0) (w816767 e la 1) (w816767 e la 2) := by
  simp [w960498, w853463, w930388, w816767, Polynomial.coeff_map]

private theorem w400661 {n : ℕ} (q : F'[X][Y]) (hq : q.coeff n = 0) (s : Fin 3 → K') :
    w853463 n q (s 0) (s 1) (s 2) ∈ Submodule.span F' (Set.range fun p : v167553 n =>
      s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjn | rfl
  · rw [show algebraMap F' K' ((q.coeff j).coeff i) * s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j) =
      (q.coeff j).coeff i • (s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j)) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(⟨i, by omega⟩, ⟨j, hjn⟩), by simp; omega⟩, rfl⟩)
  · simp [hq]

private theorem w990381 {n : ℕ} (f : v167553 n → F') (s : Fin 3 → K') (h0 : s 0 ≠ 0) :
    s 0 ^ n * aevalAeval (w125730 s) (w949413 s) (w103290 f) =
      ∑ p, f p • (s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  simp only [w103290, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : s 0 ^ n = s 0 ^ (p.1.1 : ℕ) * s 0 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2) := by
    rw [← pow_add, ← pow_add]; congr 1; have := p.2; omega
  simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X, w125730,
    w949413, Algebra.smul_def, hk, div_pow]
  field_simp

private theorem w976228 {K'' : Type} [Field K''] {s : K''} (hs : s ≠ 0) (m : ℕ) (a b : K'') :
    a * (s ^ m * b) = s ^ m * s * (a / s * b) := by
  field_simp

end w738162

variable {g d : ℕ} {Ω : Type} {X : Ω → w194980 g d} {J : Ω → ℝ} {e : ∀ o, Fin (w738265 g d) → (X o).K} {c : ℕ}
  {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)}

theorem w969739 (hg : 2 ≤ g) (he : ∀ o, (X o).v047965 (J o) (e o))
    (h : ∀ o, ∃ G, (X o).w889952 (e o) la G) :
    ∃ G : (w314732 (fun o => (X o).F) J)[X][Y], G.Monic ∧ w856334 (8 * g - 8) G ∧
      ∀ o, (X o).w889952 (e o) la (G.map (mapRingHom (w314732.v080867 o))) := by
  classical
  choose G₀ hG₀ using h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn]
  have hs0 : ∀ o, w816767 (e o) la 0 ≠ 0 := fun o => (hG₀ o).v915263.1
  have w083233 : ∀ o, (G₀ o).natDegree = n := fun o => hn ▸ (hG₀ o).v416253 hg
  have w446516 : ∀ o, w856334 n (G₀ o) := fun o => hn ▸ (hG₀ o).w641877 hg
  have hΨ : (-(w444146 (R := w314732 (fun o => (X o).F) J) (la 2) ^ n)).IsHomogeneous n := by
    have := ((w297057 (R := w314732 (fun o => (X o).F) J) (la 2)).pow n).neg
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := w314732.w745916 e (fun o => hn ▸ (he o).w520374)
    (fun p : v167553 n => w544690 la n p) _ (fun p => w081044 la p) hΨ (fun o => by
      have hP := (hG₀ o).w342427
      have hq : (G₀ o - Y ^ n).coeff n = 0 := by
        rw [coeff_sub, coeff_X_pow_self, ← w083233 o, hP.monic.coeff_natDegree, sub_self]
      have heq : w853463 n (G₀ o - Y ^ n) (w816767 (e o) la 0) (w816767 (e o) la 1) (w816767 (e o) la 2) =
          -(w816767 (e o) la 2 ^ n) := by
        have h0 := hP.aeval_eq_zero
        simp only [w125730, w949413] at h0
        rw [((w446516 o).v121055 (w088309 n)).w442375 (hs0 o), map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
          mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      have w573381 : MvPolynomial.aeval (e o) ((-(w444146 (R := w314732 (fun o => (X o).F) J) (la 2) ^ n)).map (w314732.v080867 o)) =
          -(w816767 (e o) la 2 ^ n) := by
        simp [w930388, w816767]
      simp only [w405648]
      rw [w573381, ← heq]
      exact w400661 _ hq _)
  refine ⟨Y ^ n + w103290 c, monic_X_pow_add (w908394 c), (w088309 n).add (w685250 c), fun o => ?_⟩
  have hP := (hG₀ o).w342427
  have w428092 : (Y ^ n + w103290 c).map (mapRingHom (w314732.v080867 o)) =
      Y ^ n + w103290 fun p => (c p).1 o := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, w189309]
    rfl
  rw [w428092]
  convert hG₀ o
  rw [← sub_eq_zero]
  refine hP.w135402 ?_ ?_
  · have w713276 := hP.monic.ne_zero
    have w795580 : (G₀ o - Y ^ n).degree < (n : WithBot ℕ) := by
      have := degree_sub_lt_left (p := G₀ o) (q := Y ^ n) (by
        rw [degree_eq_natDegree w713276, w083233 o, degree_X_pow]) w713276
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_eq_natDegree w713276, w083233 o] at this
    rw [w083233 o, show Y ^ n + w103290 (fun p => (c p).1 o) - G₀ o =
      w103290 (fun p => (c p).1 o) - (G₀ o - Y ^ n) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (w908394 _) w795580)
  · have key := w990381 (fun p => (c p).1 o) _ (hs0 o)
    have w734129 := hc o
    simp only [map_neg, map_pow, w930388, w405648] at w734129
    rw [← w734129] at key
    have h1 : w816767 (e o) la 0 ^ n * aevalAeval (w125730 (w816767 (e o) la)) (w949413 (w816767 (e o) la))
        (Y ^ n + w103290 fun p => (c p).1 o) = 0 := by
      rw [map_add, mul_add, key, map_pow, aevalAeval_Y, w949413, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      simp [w816767]
    rw [map_sub, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hs0 o)), hP.aeval_eq_zero, sub_zero]

theorem w628980 (hg : 2 ≤ g) (he : ∀ o, (X o).v047965 (J o) (e o))
    (h : ∀ o, ∃ G, (X o).w889952 (e o) la G) (a : Fin (w738265 g d)) :
    (fun o => e o a / w816767 (e o) la 0) ∈ w179269 (fun o => (X o).F) J
      (fun o => w125730 (w816767 (e o) la)) fun o => w949413 (w816767 (e o) la) := by
  classical
  obtain ⟨G, -, w112793, hG⟩ := w969739 hg he h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn] at w112793
  have hs0 : ∀ o, w816767 (e o) la 0 ≠ 0 := fun o => (hG o).v915263.1
  have w107972 : ∀ o, MvPolynomial.aeval (e o) ((MvPolynomial.X a * w960498 la (n - 1) (derivative G)).map
      (w314732.v080867 o)) = w816767 (e o) la 0 ^ n * (e o a / w816767 (e o) la 0 *
        aevalAeval (w125730 (w816767 (e o) la)) (w949413 (w816767 (e o) la))
          (derivative (G.map (mapRingHom (w314732.v080867 o))))) := fun o => by
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [w581990, ← derivative_map,
      ((w112793.map _).v367928).w442375 (hs0 o), ← pow_sub_one_mul (by omega : n ≠ 0)]
    exact w976228 (hs0 o) _ _ _
  have hΨ : (MvPolynomial.X a * w960498 la (n - 1) (derivative G)).IsHomogeneous n := by
    have := (MvPolynomial.isHomogeneous_X _ a).mul (w455780 la (n - 1) (derivative G))
    rwa [show 1 + (n - 1) = n by omega] at this
  obtain ⟨c, hc⟩ := w314732.w745916 e (fun o => hn ▸ (he o).w520374)
    (fun p : v167553 n => w544690 la n p) _ (fun p => w081044 la p) hΨ (fun o => by
      obtain ⟨A, w057948, w552858, hA⟩ := (hG o).w127794 hg (s := e o a)
        ((he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
      rw [← hn] at w057948 w552858
      rw [w107972, hA]
      simp only [w125730, w949413]
      rw [← w552858.w442375 (hs0 o)]
      simpa only [w405648, w816767] using
        w400661 A (coeff_eq_zero_of_degree_lt w057948) (w816767 (e o) la))
  refine ⟨w103290 c, derivative G, fun o => ⟨?_, ?_⟩⟩
  · rw [w576631, ← derivative_map]
    exact (hG o).v915263.2.1
  · rw [w576631, w576631, ← derivative_map]
    refine mul_left_cancel₀ (pow_ne_zero n (hs0 o)) ?_
    rw [← w107972, hc o, w189309, w990381 _ _ (hs0 o)]
    simp only [w405648]
    rfl

theorem w921644 (hg : 2 ≤ g) (he : ∀ o, (X o).v047965 (J o) (e o))
    (h : ∀ o, ∃ G, (X o).w889952 (e o) la G) {c' : ℕ} (la' : Fin 3 → Fin (w738265 g d) → Fin (c' + 1)) :
    (fun o => w125730 (w816767 (e o) la')) ∈ w179269 (fun o => (X o).F) J
        (fun o => w125730 (w816767 (e o) la)) (fun o => w949413 (w816767 (e o) la)) ∧
      (fun o => w949413 (w816767 (e o) la')) ∈ w179269 (fun o => (X o).F) J
        (fun o => w125730 (w816767 (e o) la)) fun o => w949413 (w816767 (e o) la) := by
  have hs0 : ∀ o, w816767 (e o) la 0 ≠ 0 := fun o => (h o).choose_spec.v915263.1
  have hw : ∀ k, (fun o => w816767 (e o) la' k / w816767 (e o) la 0) ∈ w179269
      (fun o => (X o).F) J (fun o => w125730 (w816767 (e o) la)) (fun o => w949413 (w816767 (e o) la)) := by
    intro k
    have : (fun o => w816767 (e o) la' k / w816767 (e o) la 0) =
        ∑ a, ((la' k a : ℕ) : ∀ o, (X o).K) * fun o => e o a / w816767 (e o) la 0 := by
      funext o
      simp [w816767, w807636, Finset.sum_div, mul_div_assoc]
    rw [this]
    exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (w628980 hg he h a)
  have hq : ∀ k k', (fun o => w816767 (e o) la' k / w816767 (e o) la' k') =
      fun o => w816767 (e o) la' k / w816767 (e o) la 0 / (w816767 (e o) la' k' / w816767 (e o) la 0) :=
    fun k k' => funext fun o => (div_div_div_cancel_right₀ (hs0 o) _ _).symm
  exact ⟨by simpa only [w125730, hq] using w179269.v863220 (hw 1) (hw 0),
    by simpa only [w949413, hq] using w179269.v863220 (hw 2) (hw 0)⟩

end w439130.w250134
