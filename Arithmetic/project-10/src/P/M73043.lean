module
public import P.M10469

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w439130.w966260.Loc

open Polynomial NumberField w439130.w966260.Core

theorem w439312 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (w294026 c t) = w294026 c fun l => (t l : L) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [w294026]) fun i => ?_
  cases i <;> simp [w294026, eq_ratCast]

theorem w577546 {γ σ ν ζ φ S : Type} [CommRing S] {δ : ℕ} (c : γ → ℤ)
    (x : σ ⊕ w373012 ν ζ φ δ → S) :
    (w294026 c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map id (w570199 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      w294026 c (x ∘ w570199) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [w294026]) fun i => ?_
  cases i <;> simp [w294026, w570199]

theorem w611891 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {p : R[X]} {n : ℕ}
    (hp : p.degree < n) (x : S) : p.eval₂ f x = ∑ k : Fin n, f (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' f ((natDegree_lt_iff_degree_lt h0).2 hp) x,
      Fin.sum_univ_eq_sum_range (fun k => f (p.coeff k) * x ^ k) n]

def w063226 {ζ : Type} {δ : ℕ} (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : w249891 ζ δ → ℚ
  | .inl (i, j, k) => if j = 0 then (θ i).coeff k else (e' i).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => if j = 0 then vp else β

structure w241553 {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : w263970 B η ζ) (χ : B →+* R)
    (𝒞' : w263970 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  w646542 : ∀ i, (𝒞.w646542 i).map χ = (𝒞'.w646542 i).map χ'
  be : ∀ x, 𝒞.be.eval₂ χ x = 𝒞'.be.eval₂ χ' x
  e : ∀ x, 𝒞.e.eval₂ χ x = 𝒞'.e.eval₂ χ' x
  y : ∀ j x, (𝒞.y j).eval₂ χ x = (𝒞'.y j).eval₂ χ' x
  w456816 : ∀ i x, (𝒞.w456816 i).eval₂ χ x = (𝒞'.w456816 i).eval₂ χ' x
  w476996 : ∀ i x, (𝒞.w476996 i).eval₂ χ x = (𝒞'.w476996 i).eval₂ χ' x
  θ : ∀ i x, (𝒞.θ i).eval₂ χ x = (𝒞'.θ i).eval₂ χ' x
  e' : ∀ i x, (𝒞.e' i).eval₂ χ x = (𝒞'.e' i).eval₂ χ' x

section Agree

variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : w263970 B η ζ} {χ : B →+* R} {𝒞' : w263970 B' η ζ} {χ' : B' →+* R}

def w241553.w883369 (h : w241553 𝒞 χ 𝒞' χ') (S : 𝒞'.w565168 χ' A E) : 𝒞.w565168 χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  w883369 := ⟨h.W.trans S.w883369.1, fun i => (h.w646542 i).trans (S.w883369.2 i)⟩
  w456816 := fun i a => (h.w456816 i _).trans (S.w456816 i a)

theorem w241553.w180221 (h : w241553 𝒞 χ 𝒞' χ') (S : 𝒞'.w565168 χ' A E) (T : w189047 R η ζ A E) :
    (h.w883369 S).w077896 T ↔ S.w077896 T := by
  simp only [w263970.w565168.w077896, w241553.w883369, h.D, h.vp, h.β, h.be, h.e, h.y, h.θ, h.e', h.w476996]

theorem w241553.w023851 (h : w241553 𝒞 χ 𝒞' χ') (S : 𝒞'.w565168 χ' A E) (k₂ : ℕ) :
    (h.w883369 S).v893965 k₂ ↔ S.v893965 k₂ := by
  simp only [w263970.w565168.v893965, w241553.w883369, h.D, h.vp, h.β, h.e, h.θ, h.e']

end Agree

theorem w669041 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (w294026 c t)).eval₂ (algebraMap ℚ L) x = P.eval₂ (w294026 c fun l => (t l : L)) x := by
  rw [eval₂_map, w439312]

theorem w145125 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ((w294026 c t P : ℚ) : L) = w294026 c (fun l => (t l : L)) P := by
  rw [← w439312 c t, RingHom.comp_apply, eq_ratCast]

theorem w990478 {γ σ ν η ζ φ L : Type} [Field L] [NumberField L] (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ)
    (δ : ℕ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ)
    (hθ : ∀ i, (θ i).degree < δ) (w681963 : ∀ i, (e' i).degree < δ) (he : e.degree < δ)
    (t' : σ ⊕ w373012 ν ζ φ δ → ℚ) (w536946 : t' ∘ w570199 = t) (w568858 : ∀ v, t' (w238639 none v) = w063226 θ e' e vp β v) :
    w241553 (w575919 𝒜 δ none) (w294026 c fun l => (t' l : L)) ((w149447 𝒜 𝒜.inf c t).v169393 θ e' e vp β)
      (algebraMap ℚ L) := by
  have hχ : (w294026 c fun l => (t' l : L)).comp
      (MvPolynomial.rename (R := ℤ) (Sum.map id (w570199 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (w294026 c t) := by
    rw [w577546, w439312, ← w536946]
    rfl
  have hV : ∀ v, (w294026 c fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (w238639 none v))) =
      algebraMap ℚ L (w063226 θ e' e vp β v) := by
    intro v
    simp [w294026, w568858, eq_ratCast]
  have hsum : ∀ (p : ℚ[X]), p.degree < δ → ∀ (V : Fin δ → w249891 ζ δ),
      (∀ k, w063226 θ e' e vp β (V k) = p.coeff k) → ∀ x : L,
      (∑ k : Fin δ, C (MvPolynomial.X (R := ℤ) (Sum.inr (w238639 (σ := σ) (ν := ν) none (V k)) : γ ⊕ _)) *
        X ^ (k : ℕ)).eval₂ (w294026 c fun l => (t' l : L)) x = p.eval₂ (algebraMap ℚ L) x := by
    intro p hp V w534393 x
    rw [w611891 _ hp x, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hV, w534393]
  simp only [w575919, w149447, w263970.v169393, Option.getD_none]
  refine ⟨RingHom.congr_fun hχ 𝒜.D, by simpa [w063226] using hV (.inr (.inr 0)),
    by simpa [w063226] using hV (.inr (.inr 1)), ?_, fun i => ?_, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum e he (fun k => .inr (.inl k)) (fun k => by simp [w063226]) x
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum (θ i) (hθ i) (fun k => .inl (i, 0, k)) (fun k => by simp [w063226]) x
  · exact hsum (e' i) (w681963 i) (fun k => .inl (i, 1, k)) (fun k => by simp [w063226]) x

theorem w150978 : w463438 := by
  intro w991390 w926984 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N D' b hk₂ w336452
  obtain ⟨w410163, w162504⟩ := w991390 γ σ ν η ζ φ 𝒜 δ k 𝒜.inf
  obtain ⟨cN, w133564⟩ := w926984 δ k₁ k₂ (Fintype.card η + Fintype.card ζ) hk₂
  refine ⟨cN * (w410163 + 1), ?_⟩
  intro J c t L _ _ _ ϑ τ h w167635 hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := w162504 J c t L ϑ w167635
  obtain ⟨w577380, w556183, w388651⟩ := hτ τ
  have w513829 : 1 ≤ J := w167635.size.1
  have hD : (w149447 𝒜 𝒜.inf c t).D ≠ 0 := w167635.w765667.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.w139685 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.w456816 i a₀, hΘ]
    exact w669041 c t _ ϑ
  have w107972 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (w294026 c t)) / (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L) =
        w634623 c (w851393.v749107 t L) x P / w294026 c (w851393.v749107 t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact w669041 c t P x) (w145125 c t 𝒜.D)
  have w989778 : ∀ j, ‖τ (aeval (S.Θ a₀) ((w149447 𝒜 𝒜.inf c t).y j) / (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (w107972 _ ϑ)).le.trans (hy j)
  have w470140 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((w149447 𝒜 𝒜.inf c t).w476996 i) /
      (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (w107972 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (w149447 𝒜 𝒜.inf c t).be / (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.v996149 c t ϑ 𝒜.inf := by
    rw [hΘ]; exact w107972 _ ϑ
  obtain ⟨θ, e', e, vp, β, w201916, w319278, w092569, hβ⟩ :=
    w133564 L η ζ A E (w149447 𝒜 𝒜.inf c t) S a₀ τ (w410163 * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh w577380 w556183 w388651 w989778 w470140
  have w795580 : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (w201916.1 p hp).1
  have key : (cN : ℝ) * (w410163 * J + 1) ≤ ((cN * (w410163 + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg w410163 : (0 : ℝ) ≤ w410163)]
  have w814361 : β ≠ 0 := fun h0 => w319278.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨w063226 θ e' e vp β, fun v => ?_, by simpa [w063226] using w814361, ?_, fun t' w536946 w568858 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [w063226]
      split_ifs
      · exact ((w201916.1 (θ i) (by simp)).2 l).trans key
      · exact ((w201916.1 (e' i) (by simp)).2 l).trans key
    · exact ((w201916.1 e (by simp)).2 l).trans key
    · simp only [w063226]
      split_ifs
      · exact w201916.2.1.trans key
      · exact w201916.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [w063226] using this
  · have w535100 := w990478 (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => w795580 _ (by simp)) (fun i => w795580 _ (by simp)) (w795580 _ (by simp)) t' w536946 w568858
    obtain ⟨-, hCS⟩ := w336452 L (w294026 c fun l => (t' l : L))
    obtain ⟨w047304, hunit⟩ := hCS A E (w535100.w883369 (S.v169393 θ e' e vp β))
    have w348546 : w294026 c (fun l => (t' l : L)) D' ≠ 0 := w047304 ((w535100.w023851 _ k₂).2 w319278)
    refine ⟨fun h0 => w348546 (by rw [← w145125, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, w604799, w112801, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 w348546)
    have w287887 : r a ∈ T.w382262 := hrange ▸ Set.mem_range_self a
    have hb := w092569 T ((w535100.w180221 _ T).1 w604799) w112801 (r a) w287887
    have hra : ((w294026 c t' (b a) / w294026 c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, w145125, w145125, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ w348546)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg w410163 : (0 : ℝ) ≤ w410163)]

end w439130.w966260.Loc
