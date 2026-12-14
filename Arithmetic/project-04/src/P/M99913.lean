module
public import P.M37426
public import P.M32959

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module MvPolynomial w439130.V.w618655 w596018

private theorem w586498 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {g g' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : w536890 g t) : w536890 g' t := by
  obtain ⟨H, hH, hb, he⟩ := ht
  exact ⟨H, hH, w586498 h hb, he⟩

private theorem w326829 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : g ≤ g') (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, he⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, w713276, he⟩

private theorem w864752 {g g' : ℕ} {P : w351061.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w211533 h (hP.2.2.1 b),
    fun j => w586498 h (hP.2.2.2 j)⟩

private theorem w413011 {k : Type} [Field k] [NumberField k] {V : w596018 k}
    {D : V.X.IdealSheafData} {g g' : ℕ} {d : V.w001041 D} {T : Fin V.dim → Fin (V.M + 1)}
    {N : ℕ} {ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]} (h : g ≤ g') (hs : w921137 g d T ω) :
    w921137 g' d T ω := by
  obtain ⟨h₁, h₂, ⟨t, ht, u, hu, hD⟩, h₄⟩ := hs
  refine ⟨w864752 h h₁, h₂.trans h,
    ⟨t, ht.trans h, u, fun l => w326829 h (hu l), hD⟩, fun i => ?_⟩
  obtain ⟨f, hf, he⟩ := h₄ i
  exact ⟨f, w326829 h hf, he⟩

private theorem w998951 (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  let f : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ :=
    fun H m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  refine Set.Finite.of_finite_image (f := f)
    ((Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩
    rw [Set.mem_univ_pi]
    intro m
    set c := H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc : c.natAbs ≤ 2 ^ e := by
      by_cases hm : (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) hm).trans hH.2
      · simp [c, MvPolynomial.notMem_support_iff.mp hm]
    have habs : |c| ≤ 2 ^ e := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
    exact Set.mem_Icc.2 (abs_le.1 habs)
  · intro H₁ h₁ H₂ h₂ heq
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun heq fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      simpa [f] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      have hlt : ∀ H : MvPolynomial σ ℤ, v992012 e H → H.coeff m = 0 := fun H hH =>
        coeff_eq_zero_of_totalDegree_lt (hH.1.trans_lt (hi.trans_le
          (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.2 (by omega)))))
      rw [hlt _ h₁, hlt _ h₂]

private theorem w847821 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  intro h
  have w428092 : H.map (algebraMap ℤ ℚ) = 0 :=
    (algebraicIndependent_iff.1 hx) _ (by rw [aeval_map_algebraMap]; exact h)
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [w428092]; simp))

private theorem w306758 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : σ → A) (H : MvPolynomial σ ℤ) : f (aeval x H) = aeval (fun i => f (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w487760 {k : Type} [Field k] [NumberField k]
    {V : w596018 k} {D : V.X.IdealSheafData} (d : V.w001041 D)
    (T : Fin V.dim → Fin (V.M + 1)) :
    (d.v399641.x ∘ fun l => w667799 (T l)) = fun l => V.coord (T l) / V.coord 0 := by
  funext l
  have h₁ : (⟨2 * (T l : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = T l :=
    Fin.ext (by change 2 * (T l : ℕ) / 2 = _; omega)
  have h₂ : 2 * (T l : ℕ) % 2 = 0 := by omega
  simp only [Function.comp, w001041.v399641, w335257, w741981, w667799, h₂, pow_zero, mul_one]
  rw [h₁]

theorem w150433 : w444175 := by
  classical
  intro hS G hG k _ _ V D hD a N ω hω r ε hε
  obtain ⟨g₀, d, T, w980040⟩ := hS k V D hD (N + 1) ω
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  set g := g₀ + a + n with hg
  have w240261 : w921137 g d T ω := w413011 (by omega) w980040
  set E : ℕ := ∑ j ∈ Finset.range (r + 1), G (g + j) with hE
  have hGE : ∀ j ≤ r, G (g + j) ≤ E := fun j hj =>
    Finset.single_le_sum (f := fun j => G (g + j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hind : AlgebraicIndependent ℚ fun l => V.coord (T l) / V.coord 0 := by
    rw [← w487760 d T]
    exact w240261.1.2.1
  set S := (w998951 E (Fin V.dim)).toFinset.filter (· ≠ 0) with w677583
  set Φ : V.K := ∏ H ∈ S, aeval (fun l => V.coord (T l) / V.coord 0) H with w149044
  have hΦ : Φ ≠ 0 := Finset.prod_ne_zero_iff.2 fun H hH =>
    w847821 hind (Finset.mem_filter.1 hH).2
  set A : Set V.K := insert Φ⁻¹ (Set.range fun i => V.coord i / V.coord 0) with w948971
  have w153802 : (Algebra.adjoin ℚ A).FG :=
    ⟨insert Φ⁻¹ (Finset.univ.image fun i => V.coord i / V.coord 0), by simp [w948971]⟩
  obtain ⟨Z, w512847, hreg⟩ := w070437 k V _ w153802
  refine ⟨Z, E, w512847, ?_⟩
  intro F _ _ _ hr P w144009 w883164 y z hy hz
  have w207605 : ∀ f ∈ A, w078076 P.pt f := fun f hf => hreg P.pt w144009 f (Algebra.subset_adjoin hf)
  choose s hs using fun i => w207605 _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := w207605 Φ⁻¹ (Set.mem_insert _ _)
  obtain ⟨w, c, hw, hc, ⟨j, hj⟩, hyc⟩ := id hy
  have inj := IsFractionRing.injective (V.X.presheaf.stalk P.pt) V.K
  have hc₀ : algebraMap _ V.K (c 0) ≠ 0 := fun h => V.w979042 0 (by rw [hc 0, h, zero_smul])
  have hcs : ∀ i, c i = s i * c 0 := fun i => inj (by
    rw [map_mul, hs i]
    change _ = V.coord i / V.coord 0 * _
    rw [hc i, hc 0, smul_eq_mul, smul_eq_mul]
    field_simp)
  have w407711 : IsUnit (c 0) := isUnit_of_mul_isUnit_right (hcs j ▸ hj)
  set ψ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
    with w712321
  have w994389 : ∀ i, y i = ψ (c i) := fun i => hyc i
  have hy₀ : y 0 ≠ 0 := by
    rw [w994389 0]
    exact (map_ne_zero P.iso).2 (w407711.map (V.X.residue P.pt).hom).ne_zero
  have w336925 : ∀ i, ψ (s i) = y i / y 0 := fun i => by
    rw [eq_div_iff hy₀, w994389 i, w994389 0, hcs i, map_mul]
  have hr₀ : 0 < finrank k F := Module.finrank_pos
  rcases hG g k V D d T a N ω hD hω (by omega) ⟨w240261.1, w240261.2.1, w240261.2.2.2⟩ F P w883164 y z hy hz hy₀
    with hex | hle
  · exfalso
    obtain ⟨H, w004413, w954584, w387121⟩ := hex
    have w158879 : H ∈ S := Finset.mem_filter.2
      ⟨(w998951 _ _).mem_toFinset.2 (w586498 (hGE _ hr) w954584), w004413⟩
    have w488150 : Φ = algebraMap _ V.K (∏ H ∈ S, aeval (fun l => s (T l)) H) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun H _ => ?_
      rw [w306758]
      simp only [hs]
    have hq : ψ (aeval (fun l => s (T l)) H) = 0 := by
      rw [w306758]
      simp only [w336925]
      exact w387121
    have hQ : ¬ IsUnit (∏ H ∈ S, aeval (fun l => s (T l)) H) := fun hu =>
      ((isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ w158879) hu).map ψ).ne_zero hq
    apply hQ
    refine isUnit_iff_exists_inv.2 ⟨p, inj ?_⟩
    rw [map_mul, ← w488150, hp, mul_inv_cancel₀ hΦ, map_one]
  · beta_reduce at hle
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      have h₁ : 1 < (n : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hn
      have h₂ : (n : ℝ) ≤ g + 1 := by exact_mod_cast (by omega : n ≤ g + 1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hh : 0 ≤ Height.logHeight y / finrank k F :=
      div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
    have w793207 : (G (g + finrank k F) : ℝ) ≤ E := by exact_mod_cast hGE _ hr
    have := mul_le_mul_of_nonneg_right (add_le_add_left hε' (a : ℝ)) hh
    linarith

end w439130.V.w052580
