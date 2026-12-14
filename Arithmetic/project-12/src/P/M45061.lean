import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w301240

theorem v710062 {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set w450000 := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ w450000
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have w532320 : Cardinal.mk w450000 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans w532320).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → w450000))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R w450000 := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R w450000 := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := w450000) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {w450000 K : Type} [Field w450000] [Field K] (σ : w450000 →+* K) (t y : K) : w450000[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def w767388 {w450000 K : Type} [Field w450000] [Field K] (σ : w450000 →+* K) (t y : K) (w085608 : w450000[X]) : Prop :=
  y ^ 2 = w085608.eval₂ σ t ∧ ∀ A B : w450000[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem w013302 {w450000 : Type} [Field w450000] (w085608 : w450000[X]) (G : w450000[X][X]) :
    (G %ₘ (X ^ 2 - C w085608)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C w085608 : w450000[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C w085608 : w450000[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem w362701 {w450000 K : Type} [Field w450000] [Field K] {σ : w450000 →+* K} {t y : K} {w085608 : w450000[X]}
    (hy : y ^ 2 = w085608.eval₂ σ t) (G : w450000[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C w085608)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C w085608)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C w085608 : w450000[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C w085608) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C w085608)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C w085608)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (w013302 w085608 G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem w739226 {w450000 K : Type} [Field w450000] [Field K] {σ : w450000 →+* K} {t y : K} {w085608 : w450000[X]}
    (h : w767388 σ t y w085608) (G : w450000[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C w085608) = 0 := by
  rw [w362701 h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (w013302 w085608 G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem w118672 {w450000 K K' : Type} [Field w450000] [Field K] [Field K'] {σ : w450000 →+* K} {t y : K}
    {σ' : w450000 →+* K'} {t' y' : K'} {w085608 : w450000[X]} (h : w767388 σ t y w085608) (h' : w767388 σ' t' y' w085608)
    (G : w450000[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [w739226 h, w739226 h']

theorem v255836 {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : w057554.v645675 f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, w722735, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← w722735]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem w531677 {w450000 k K : Type} [Field w450000] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : w057554.v645675 f t y) (φ : w450000 →+* k) (w085608 : w450000[X]) (hf : w085608.map φ = f) :
    w767388 ((algebraMap k K).comp φ) t y w085608 := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := v255836 h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem w201548 {w450000 k K : Type} [Field w450000] [Field k] [Field K] (τ : k →+* K) (φ : w450000 →+* k)
    (t y : K) (G : w450000[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem w041479 {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    w016495 (fun i => g (u i)) = g (w016495 u) := by
  simp only [w016495, w324735, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem w619101 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    w016495 (fun i => c * u i) = c ^ 8 * w016495 u := by
  simp only [w016495, w324735]
  ring

theorem v563462 {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (w345138 k a → w345138 k b) ∧ ((v774258 fun i => a i ^ N) → v774258 fun i => b i ^ N) ∧
      ((w978455 fun i => b i ^ N) → w978455 fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ v137121 j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ v137121 j) i := by
      ext i
      simp [hp]
    rw [this, w619101, h, mul_zero]

theorem transfer {w450000 k L L' R : Type} [Field w450000] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra w450000 R] (φ : R →+* L) (ψ : R →+* L') (σ : w450000 →+* k)
    (e : w450000 →+* ℂ) (hφ : ∀ c, φ (algebraMap w450000 R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap w450000 R c) = algebraMap ℂ L' (e c))
    (w441061 : ∀ r, φ r = 0 ↔ ψ r = 0)
    (w745081 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : w030724 ℂ L') (hg : w236986 ℂ L' ≤ 1) (hP : w062329 ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : w345138 k fun i => φ (α i)) (hp : v774258 fun i => φ (α i) ^ N) :
    w978455 fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, w441061, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : v774258 fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (w441061 _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (w441061 _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (w441061 _).2 this
  have hm' : w345138 ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := w745081 _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap w450000 R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), w016495 ((fun i => g (α i) ^ N) ∘ v137121 j) =
      g (w016495 ((fun i => α i ^ N) ∘ v137121 j)) := by
    intro S _ g
    rw [← w041479]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (w441061 _).2 hj

theorem v010477 {w450000 : Type} [Field w450000] (e : w450000 →+* ℂ) (P Q : w450000[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem v957874 {w450000 L' : Type} [Field w450000] [Field L'] [Algebra ℂ L'] (e : w450000 →+* ℂ) (w085608 : w450000[X])
    {t' y' : L'} (hD : w057554.v645675 (w085608.map e) t' y') (r s : w450000[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = w085608.eval₂ ((algebraMap ℂ L').comp e) t' := (w531677 hD e w085608 rfl).1
  rw [w362701 hy] at h hs
  rw [w362701 hy] at h
  generalize (r %ₘ (X ^ 2 - C w085608)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C w085608)).coeff 1 = w971503 at h
  generalize (s %ₘ (X ^ 2 - C w085608)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C w085608)).coeff 1 = w643057 at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := v255836 hD (A1.map e - C c * A2.map e) (w971503.map e - C c * w643057.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : w643057 ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact v010477 e w971503 w643057 c hB (sub_eq_zero.1 this.2)
  · exact v010477 e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem w500995 {w450000 : Type} [Field w450000] (e : w450000 →+* ℂ) (w085608 : w450000[X]) (hsq : Squarefree (w085608.map e))
    (w795580 : (w085608.map e).natDegree = 3) (w471291 : w113691) (w833363 : v748001) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), w030724 ℂ L' ∧
      w236986 ℂ L' ≤ 1 ∧ w057554.v645675 (w085608.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := w833363 ℂ (w085608.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [w471291 ℂ L' (w085608.map e) t' y' hsq (by omega) hD, w795580]

theorem v179057 {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem w044662 {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : w057554.v645675 f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := v179057 t y r hr
  obtain ⟨D, rfl⟩ := v179057 t y s hs
  exact ⟨G, D, rfl⟩

theorem v927822 {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem w435636 {k : Type} [Field k] (w450000 : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ w450000) :
    ∃ P0 : w450000[X], P0.map w450000.subtype = P := by
  have : P ∈ lifts w450000.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem w401165 {k : Type} [Field k] (w450000 : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ w450000) :
    ∃ w400965 : w450000[X][X], w400965.map (mapRingHom w450000.subtype) = G := by
  have : G ∈ lifts (mapRingHom w450000.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := w435636 w450000 (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem w451331 (w471291 : w113691) (w833363 : v748001) (w528673 : w062329 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (w795580 : f.natDegree = 3) (hD : w057554.v645675 f t y)
    (hm : w345138 k a) (hp : v774258 fun i => a i ^ N) : w978455 fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := v927822 (ev (algebraMap k L) t y) a h0 (fun i => w044662 hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set w450000 := Subfield.closure S
  obtain ⟨e⟩ := v710062 S hS
  have hmem : ∀ x ∈ S, x ∈ w450000 := fun x hx => Subfield.subset_closure hx
  choose w400965 w736210 using fun i =>
    w401165 w450000 (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨w085608, w029106⟩ := w435636 w450000 f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : w085608.Separable := (separable_map w450000.subtype).1
    (w029106 ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have w429333 : Squarefree (w085608.map e) := ((separable_map e).2 hsep).squarefree
  have w138754 : (w085608.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map w450000.subtype, w029106, w795580]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := w500995 e w085608 w429333 w138754 w471291 w833363
  have w926297 := w531677 hD w450000.subtype w085608 w029106
  have w897748 := w531677 hD' e w085608 rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp w450000.subtype) t y (w400965 i) := fun i => by
    rw [hG i, ← w736210 i, w201548]
  obtain ⟨s1, s2, w624511⟩ := v563462 (k := k) N a _ lam hl hb
  refine w624511 (transfer (ev ((algebraMap k L).comp w450000.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') w450000.subtype e ?_ ?_ (w118672 w926297 w897748) (v957874 e w085608 hD')
    hC hg w528673 N hN w400965 (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem w318640 (w471291 : w113691) (w833363 : v748001) (w528673 : w062329 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : w345138 k a) (hp : v774258 fun i => a i ^ N) :
    w978455 fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have w660186 : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have w592256 : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, w660186 (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (w660186 (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := v927822 (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set w450000 := Subfield.closure S
  obtain ⟨e⟩ := v710062 S hS
  choose w400965 w736210 using fun i => w435636 w450000 (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set w085608 : w450000[X] := X ^ 3 - C 1
  have hfC : w085608.map e = X ^ 3 - C 1 := by simp [w085608]
  have w429333 : Squarefree (w085608.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have w138754 : (w085608.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := w500995 e w085608 w429333 w138754 w471291 w833363
  have w897748 := w531677 hD' e w085608 rfl
  let φ : w450000[X] →+* L := eval₂RingHom ((algebraMap k L).comp w450000.subtype) t
  let ψ : w450000[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (w400965 i) := fun i => by
    rw [hG i, ← w736210 i]
    simp [φ, eval₂_map]
  have w441061 : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply w592256
        refine ⟨r.map w450000.subtype, (Polynomial.map_ne_zero_iff w450000.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (w897748.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have w745081 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => v957874 e w085608 hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, w624511⟩ := v563462 (k := k) N a _ lam hl hb
  exact w624511 (transfer φ ψ w450000.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) w441061 w745081
    hC hg w528673 N hN w400965 (s1 hm) (s2 hp))

end w301240

theorem w301240 : w424799 := by
  intro w285542 w471291 w833363 w528673 k _ _ _ L _ _ N a hN w459568 hgen hm hp
  rcases w285542 k L w459568 hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, w795580, hD⟩
  · exact w301240.w318640 w471291 w833363 w528673 N a hN t ht hm hp
  · exact w301240.w451331 w471291 w833363 w528673 N a hN f t y hsq w795580 hD hm hp

end w439130.w242815
