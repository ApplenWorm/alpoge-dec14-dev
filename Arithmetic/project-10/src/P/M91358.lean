module
public import P.M10469

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial NumberField w439130.w966260.Core

theorem w862074 {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → ℤ) (x : ι → S) :
    f.comp (w294026 c x) = w294026 c (f ∘ x) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [w294026]
  · rcases i with g | l <;> simp [w294026]

private theorem w439312 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (w294026 c t) = w294026 c (fun l => (t l : L)) := by
  rw [w862074]; congr 1

theorem w478079 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : algebraMap ℚ L (w294026 c t P) = w294026 c (fun l => (t l : L)) P := by
  rw [← RingHom.comp_apply, w439312]

private theorem w669041 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (w294026 c t)).eval₂ (algebraMap ℚ L) x = w634623 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, w439312]; rfl

theorem w698159 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (D : MvPolynomial (γ ⊕ ι) ℤ) (x : L) :
    aeval x (P.map (w294026 c t)) / ((w294026 c t D : ℚ) : L) =
      w634623 c (fun l => (t l : L)) x P / w294026 c (fun l => (t l : L)) D := by
  rw [aeval_def, w669041, ← w478079, eq_ratCast]

private theorem w577546 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ w373012 ν ζ φ δ → ℚ) (ht : t' ∘ w570199 = t) :
    (w294026 c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (w570199 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (w294026 c t) := by
  subst ht
  rw [w439312]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [w294026]
  · rcases i with g | l <;> simp [w294026, w570199]

theorem w177937 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ w373012 ν ζ φ δ → ℚ) (ht : t' ∘ w570199 = t) (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    (P.map (MvPolynomial.rename (R := ℤ) (Sum.map id (w570199 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom).map
      (w294026 c fun l => (t' l : L)) = (P.map (w294026 c t)).map (algebraMap ℚ L) := by
  rw [Polynomial.map_map, Polynomial.map_map, w577546 c t t' ht]

theorem w213689 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t' : σ ⊕ w373012 ν ζ φ δ → ℚ) (f : Option φ) (v : w249891 ζ δ) :
    w294026 c (fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (w238639 f v))) = algebraMap ℚ L (t' (w238639 f v)) := by
  rw [eq_ratCast]; simp [w294026]

theorem w270245 {B R : Type} [CommRing B] [CommRing R] (χ : B →+* R) (f : ℚ →+* R) {δ : ℕ}
    (u : Fin δ → B) (p : ℚ[X]) (hp : p.degree < δ) (hu : ∀ k, χ (u k) = f (p.coeff k)) :
    (∑ k : Fin δ, C (u k) * X ^ (k : ℕ)).map χ = p.map f := by
  ext n
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < δ
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hu]
  · rw [Finset.sum_eq_zero fun (k : Fin δ) _ => ite_eq_right fun h : n = (k : ℕ) => hn (by rw [h]; exact k.2), map_zero,
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.mp hn)), map_zero]

theorem w685177 {B B' R : Type} [CommRing B] [CommRing B'] [CommRing R] {χ : B →+* R}
    {χ' : B' →+* R} {p : B[X]} {p' : B'[X]} (hp : p.map χ = p'.map χ') (x : R) :
    p.eval₂ χ x = p'.eval₂ χ' x := by
  rw [← eval_map, hp, eval_map]

structure w263970.w601227 {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : w263970 B η ζ)
    (χ : B →+* R) (𝒞' : w263970 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  be : 𝒞.be.map χ = 𝒞'.be.map χ'
  e : 𝒞.e.map χ = 𝒞'.e.map χ'
  y : ∀ j, (𝒞.y j).map χ = (𝒞'.y j).map χ'
  w456816 : ∀ i, (𝒞.w456816 i).map χ = (𝒞'.w456816 i).map χ'
  w646542 : ∀ i, (𝒞.w646542 i).map χ = (𝒞'.w646542 i).map χ'
  w476996 : ∀ i, (𝒞.w476996 i).map χ = (𝒞'.w476996 i).map χ'
  θ : ∀ i, (𝒞.θ i).map χ = (𝒞'.θ i).map χ'
  e' : ∀ i, (𝒞.e' i).map χ = (𝒞'.e' i).map χ'

section
variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : w263970 B η ζ} {χ : B →+* R} {𝒞' : w263970 B' η ζ} {χ' : B' →+* R}

def w263970.w565168.w384272 (h : 𝒞.w601227 χ 𝒞' χ') (S : 𝒞'.w565168 χ' A E) : 𝒞.w565168 χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  w883369 := ⟨by rw [h.W]; exact S.w883369.1, fun i => by rw [h.w646542 i]; exact S.w883369.2 i⟩
  w456816 i a := (w685177 (h.w456816 i) _).trans (S.w456816 i a)

theorem w263970.w565168.w040304 (h : 𝒞.w601227 χ 𝒞' χ') (S : 𝒞'.w565168 χ' A E) {k₂ : ℕ}
    (hS : S.v893965 k₂) : (S.w384272 h).v893965 k₂ := by
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := hS
  refine ⟨by rw [h.D]; exact h1, by rw [h.vp]; exact h2, by rw [h.β]; exact h3,
    fun i x y hxy => h4 i ?_, fun i σ => ?_, ?_⟩
  · simp only [w685177 (h.θ i)] at hxy; exact hxy
  · rw [w685177 (h.e' i)]; exact h5 i σ
  · simp only [w685177 h.e]; exact w911673

theorem w263970.w565168.w489225 (h : 𝒞.w601227 χ 𝒞' χ') (S : 𝒞'.w565168 χ' A E) {T : w189047 R η ζ A E}
    (hT : (S.w384272 h).w077896 T) : S.w077896 T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  refine ⟨h1, h2.trans h.vp, h3.trans h.β, fun i σ => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact (h4 i σ).1.trans (w685177 (h.θ i) _)
  · exact (h4 i σ).2.1.trans (w685177 (h.e' i) _)
  · rw [← h.D]; exact (h4 i σ).2.2.trans (w685177 (h.w476996 i) _)
  · exact (h5 a).1.trans (w685177 h.e _)
  · rw [← h.D]; exact (h5 a).2.1.trans (w685177 h.be _)
  · rw [← h.D]; exact ((h5 a).2.2 j).trans (w685177 (h.y j) _)
end

def w924487 {ζ : Type} (δ : ℕ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : w249891 ζ δ → ℚ
  | .inl (i, j, k) => (![θ i, e' i] j).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => ![vp, β] j

theorem w594835 : w472276 := by
  intro w991390 w037350 w785301 w451368 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N g D' b hk₂ w336452
  obtain ⟨w459056, hS⟩ := w991390 γ σ ν η ζ φ 𝒜 δ k g
  obtain ⟨cN, hN⟩ := w037350 δ k₁ k₂ hk₂
  refine ⟨cN * (1 + w459056 + k), fun J c t L _ _ _ ϑ Ps w w167635 w077374 hPs => ?_⟩
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, w295866, hfin, -⟩ := hS J c t L ϑ w167635
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → w682678 L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.w139685 c t ϑ g i := fun i => by
    rw [← S.w456816 i a₀, hΘ]; exact w669041 c t (𝒜.w456816 g i) ϑ
  obtain ⟨θ, e', e, vp, β, w898539, w319278, hq⟩ := hN L η ζ A E (w149447 𝒜 g c t) S a₀ (𝒜.w598983 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) w167635.field.1 hA hE
    w167635.w765667.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨w430579, hyv, w525928, w652731⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p w430579
      rw [hw' p]
      refine ⟨w430579, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(w652731 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (w294026 c t)) / ((w294026 c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, w698159, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.w476996 g i).map (w294026 c t)) /
          ((w294026 c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, w698159, zpow_zero, map_one]; exact w525928 i
      · rw [hx i]; exact (w652731 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + w459056 + k) : ℕ) : ℝ) * J := by
    have w147088 := w785301 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact w077374
    rw [← sub_nonneg]
    have w513829 := w167635.size.1
    have w133564 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (w147088.trans w295866) hsum) w133564,
      mul_le_mul_of_nonneg_left w513829 w133564]
  refine ⟨w924487 δ θ e' e vp β, fun v => ?_,
    fun h0 => w319278.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((w898539.1 (θ i) (by simp)).2 k).trans hH
      · exact ((w898539.1 (e' i) (by simp)).2 k).trans hH
    · exact ((w898539.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact w898539.2.1.trans hH
      · exact w898539.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (w294026 c t)) / ((w294026 c t 𝒜.D : ℚ) : L) = 𝒜.v996149 c t ϑ g := by
      rw [hΘ]; exact w698159 c t (𝒜.be g) 𝒜.D ϑ
    have w330382 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at w330382
    rw [← hbv]; exact w330382
  · have w795580 : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (w898539.1 a ha).1
    have hSI : (w575919 𝒜 δ (some g)).w601227 (w294026 c fun l => (t' l : L))
        ((w149447 𝒜 g c t).v169393 θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (w577546 c t t' ht) 𝒜.D
        vp := (w213689 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (w213689 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := w177937 c t t' ht 𝒜.W
        be := w177937 c t t' ht (𝒜.be g)
        e := w270245 _ _ (fun k => MvPolynomial.X (Sum.inr (w238639 (σ := σ) (some g) (.inr (.inl k)))))
          e (w795580 e (by simp)) fun k => (w213689 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => w177937 c t t' ht (𝒜.y g j)
        w456816 := fun i => w177937 c t t' ht (𝒜.w456816 g i)
        w646542 := fun i => w177937 c t t' ht (𝒜.w646542 g i)
        w476996 := fun i => w177937 c t t' ht (𝒜.w476996 g i)
        θ := fun i => w270245 _ _
          (fun k => MvPolynomial.X (Sum.inr (w238639 (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (w795580 _ (by simp))
          fun k => (w213689 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => w270245 _ _
          (fun k => MvPolynomial.X (Sum.inr (w238639 (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (w795580 _ (by simp))
          fun k => (w213689 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := w336452 L (w294026 c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.v169393 θ e' e vp β).w384272 hSI)
    have w840537 := hgen (w263970.w565168.w040304 hSI _ w319278)
    have hχ : ∀ P, w294026 c (fun l => (t' l : L)) P = ((w294026 c t' P : ℚ) : L) := fun P => by
      rw [← w478079, eq_ratCast]
    have w008639 : w294026 c t' D' ≠ 0 := fun h => w840537 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, w363919, w034648, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr w840537)
    refine ⟨w008639, fun p hp a => ?_⟩
    have w415612 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (w263970.w565168.w489225 hSI _ w363919) w034648 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at w415612
    have hra : r a = ((w294026 c t' (b a) / w294026 c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast w008639)), mul_comm]
      exact h1
    rw [hra] at w415612
    by_cases hx0 : w294026 c t' (b a) / w294026 c t' D' ^ N = 0
    · simp [hx0]
    · exact (w451368 L (w p) p 0 _ (hPs p hp).1 hx0).mp w415612

end w439130.w966260.Loc
