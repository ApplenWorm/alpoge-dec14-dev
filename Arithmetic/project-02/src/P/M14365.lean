import P.M36312

noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial

private def w623087 {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem w623087.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : w623087 m d x y) (h' : w623087 m e x' y') : w623087 m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem w623087.v122109 {R : Type} [CommRing R] (m : Ideal R) : w623087 m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem w623087.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : w623087 m d x y) (k : ℕ) : w623087 m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using w623087.v122109 m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem w623087.v227210 {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, w623087 m (d i) (x i) (y i)) :
    w623087 m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using w623087.v122109 m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w728944 {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have w578897 : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [w578897]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra w713276
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem v077887 {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem w104209 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def w053130 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def w144526 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def w174055 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((w053130 s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem w024308 (P : MvPolynomial (Fin r) ℤ) :
    w053130 s P = map (algebraMap (𝓞 F) F) (w576920 s P) := by
  rw [w576920, w104209 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [w053130, Function.comp_def]

omit [NumberField F] in
private theorem w323726 (P : MvPolynomial (Fin r) ℤ) :
    (w053130 s P).coeff 0 = w144526 s P := by
  rw [← constantCoeff_eq]
  simp only [w053130, w144526, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from w104209 _ _ P]
  simp [Function.comp_def]

private theorem w186093 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ v064536 s ↔ w144526 s P = 0 := by
  rw [v064536, RingHom.mem_ker]
  simp only [w144526, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (w104209 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem w427550 {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : w923389 a (w576920 s P) 0) : w053130 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [w024308, coeff_map, hP x hx]
  simp

private theorem w515496 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ v064536 s ^ k) :
    w053130 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (w053130 s) (v064536 s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, w323726, ← w186093]
    exact hQ
  have := Ideal.mem_map_of_mem (w053130 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem w341612 {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ v064536 s) :
    w623087 (idealOfVars (Fin r) F) 1 (w053130 s g) (w174055 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases w728944 x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, w323726, (w186093 s g).1 hg]
      simp [w174055, coeff_C_mul, coeff_X]
    · simp [w174055, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem w824169 (c : MvPolynomial (Fin r) ℤ) :
    w623087 (idealOfVars (Fin r) F) 0 (w053130 s c) (C (w144526 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, w323726, coeff_zero_C, sub_self]


private theorem v151862 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ v064536 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ v064536 s)
    (htf : ∀ P ∈ v064536 s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (w174055 s (f j)) = X j := by
  classical
  set c : F := w144526 s t * ((δ : 𝓞 F) : F) with w215133
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((w186093 s t).2 h)) (by simpa using hδ)
  have w908846 : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, w144526 s (g j) * (w053130 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (w053130 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [w024308, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have w903072 : P ∈ v064536 s := by
      rw [w186093, ← w323726, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P w903072)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (w053130 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, v077887, w323726,
      (w186093 s _).1 (hf _), (w186093 s P).1 w903072, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [w215133, mul_comm]
    · have w713276 : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, w713276]
  choose g hg using w908846
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (w053130 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * w144526 s (g i j)
  have w252779 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have w689696 : B * H = 1 := mul_eq_one_comm.1 w252779
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have w804304 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun w689696 j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [w174055, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [w804304]

private theorem w279990 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ v064536 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ v064536 s)
    (htf : ∀ P ∈ v064536 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (w448513 : w053130 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ v064536 s ^ (n + 1) := by
  classical
  obtain ⟨σ, w938694, w519287⟩ := v151862 s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (w144526 s) W with w794312
  have w752278 : w053130 s (aeval f W) - aeval (w174055 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : w053130 s (aeval f W) =
        ∑ d ∈ W.support, w053130 s (W.coeff d) * ∏ i, w053130 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (w174055 s ∘ f) V =
        ∑ d ∈ W.support, C (w144526 s (W.coeff d)) * ∏ i, w174055 s (f i) ^ d i := by
      rw [w794312, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have w795580 := hW d (mem_support_iff.1 hd)
    have h := (w824169 s (W.coeff d)).mul (w623087.v227210 Finset.univ d
      (fun i => w053130 s (f i) ^ d i) (fun i => w174055 s (f i) ^ d i)
      fun i _ => by simpa using (w341612 s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, w795580] at h
    exact h.2
  have hV : aeval (w174055 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ w448513 w752278
    rwa [sub_sub_cancel] at this
  have w194465 : σ (aeval (w174055 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, w519287]
    exact aeval_X_left_apply V
  have w751958 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact w938694 i
  have w108657 : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, w194465] at this
    exact Ideal.pow_right_mono w751958 _ this
  have hcoeff : ∀ d, W.coeff d ∈ v064536 s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [w186093]
    have := (mem_pow_idealOfVars_iff' _ _).1 w108657 d (by rw [hW d h0]; omega)
    rwa [w794312, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem w277857 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, w923389 2 (w576920 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ v064536 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ v064536 s)
    (htf : ∀ P ∈ v064536 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ v064536 s ^ n)
    (w462405 : w053130 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ v064536 s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ v064536 s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have w147913 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * v064536 s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * v064536 s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at w147913
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, w325611⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 w147913
  set W' := homogeneousComponent n W with w289850
  have w220781 : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, w289850, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have w988856 : ψ (W - W') ∈ v064536 s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ w220781
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have w469183 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [w289850, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have w577541 : w053130 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← w325611, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ w462405) (w515496 s w988856)
  rw [← w325611, hsplit]
  exact Ideal.add_mem _ (w279990 s hδ hdiff hf ht htf n W' w469183 w577541) w988856

end Expansion

theorem w497294 : w635604 := by
  intro w406982 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have w773064 : P ∈ v064536 s ^ n := ih P fun μ hμ => hP μ (by omega)
    have w462405 := w427550 s hP
    by_contra hnot
    have w513829 : (v064536 s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (v064536 s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, w112325⟩ := Ideal.exists_le_maximal _ w513829
    by_cases hIM : v064536 s ≤ M
    · obtain ⟨f, hf, t, w266924, htf⟩ := w406982 F r s M hsurj hM hIM
      have hmem := w277857 s hδ hdiff hf (fun h => w266924 (hIM h)) htf n w773064 w462405
      have : t ^ n ∈ M := w112325 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact w266924 (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, w450696⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (v064536 s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact w450696 (hM.isPrime.mem_of_pow_mem _ (w112325 this))

end w439130.w906888
