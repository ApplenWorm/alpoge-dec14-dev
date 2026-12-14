import P.M26894
import P.M56668
import P.M91036
import P.M10468
import P.M91338

section

noncomputable section

namespace w403962.w494645

open w357961 w357961.w560388.w846893 Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem w332148 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev w167600 (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev w441931 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem v479433 (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (w167600 i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem w100548 {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, w167600 i a = w167600 i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [v479433, v479433, h]

private theorem w048227 (i : Fin N) (a : WittVector p Ω) :
    w167600 i (w441931 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem w534254 (i : Fin N) (f : Fin N → WittVector p Ω) :
    w167600 i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem w914716 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    w167600 i ((q.map w441931).eval t) = q.eval (w167600 i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (w167600 (p := p) (Ω := Ω) i).comp w441931 = RingHom.id _ :=
    RingHom.ext (w048227 i)
  rw [this, Polynomial.map_id]

private theorem w984336 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), w441931 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem w927135 {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem w919438 (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : v129527 K fun _ : ζ => n) (y : Ω),
      (∀ i, (w152110 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ w271546 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, w152110 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ w714333 p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := w560487 N 2 n
  obtain ⟨c₄, hc₄⟩ := w560487 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx w512847 w937202 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      w685856 p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact w396502 K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have w469849 : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v : Fin N → Ω, v = fun i => (w152110 ε i).coeff 0 := ⟨_, rfl⟩
  have w192894 : ∀ i, v i = d i * e i := fun i => by
    simp only [w573381, hd, he, w152110, ← hg, WittVector.mul_coeff_zero]
  have w961853 : ∀ i, v i ≠ 0 := fun i => by rw [w573381]; exact hw i
  have w579870 : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (w192894 i ▸ w961853 i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (w192894 i ▸ w961853 i)
  obtain ⟨u₀, w407711⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, w407711]; exact mul_inv_cancel₀ (w961853 i)
  have w639332 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, w685856 p K n F ((1 : ℕ) : ℝ) (w441931 (x l))) →
        ∀ m, w685856 p K n F ((1 : ℕ) : ℝ) ((g.map w441931).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from w469849 ▸ hgm.coeff_natDegree, map_one]
      simpa using (w756427 K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (w469849 ▸ hm), map_zero]; exact w771484 K n F _
  have w061791 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, w685856 p K n F ((1 : ℕ) : ℝ) (w441931 (x l))) →
        ∀ m, w685856 p K n F ((1 : ℕ) : ℝ) (((derivative g).map w441931).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : w685856 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using w756427 K n F (m + 1)
    simpa using (w639332 F hF (m + 1)).mul h1
  have w398680 : (g.map (w441931 (N := N))).natDegree ≤ N := natDegree_map_le.trans w469849.le
  have w490760 : ((derivative g).map (w441931 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [w469849]; exact Nat.sub_le N 1))
  have w875704 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      w685856 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, w685856 p K n F ((1 : ℕ) : ℝ) (w441931 (x l))) →
        w685856 p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map w441931).eval (WittVector.teichmuller p e)) :=
    fun F w681963 hF => w685856.eval _ (w061791 F hF) w681963 w490760
  have w513159 : (((derivative g).map w441931).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [v479433, w914716]
      simp only [w167600, WittVector.map_teichmuller, hd]
      exact w403962.v608917.w814017 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map w441931).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, w513159, WittVector.teichmuller_coeff_zero]
    funext i; exact (w192894 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => w441931 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have w205695 : w685856 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have w625527 : w685856 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have w904231 : w685856 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have w407510 : ∀ l, w685856 p K n F₁ ((1 : ℕ) : ℝ) (w441931 (x l)) := fun l => gen F₁ (some l)
  have w617317 : ∀ l, w685856 p K n F₂ ((1 : ℕ) : ℝ) (w441931 (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : w685856 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((w875704 F₁ w205695 w407510).mul w205695).v024840
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set w813652 := ((derivative g).map w441931).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with w704681
  have hI : w685856 p K n F₂ ((N + 2 : ℕ) : ℝ) w813652 :=
    ((w875704 F₂ w904231 w617317).mul w625527).mono (Nat.cast_le.2 (by omega))
  have hI0 : w813652.coeff 0 = fun i => (e i)⁻¹ := by
    rw [w704681, WittVector.mul_coeff_zero, w513159, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, w407711]
    rw [w192894 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (w579870 i), one_mul]
  set w431737 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with w301124
  have hε0 : w431737.coeff 0 = e := by rw [w301124, WittVector.coeff_mk, he]
  have w998105 : (((derivative g).map w441931).eval w431737).coeff 0 = d := funext fun i => by
    rw [v479433, w914716, w301124, w534254, hd]
  have w168476 : w685856 p K n F₂ c₂ w431737 := by
    refine hc₂ p K _ _ F₂ (g.map w441931) w431737 (e * u₀) w398680
      (fun m => (w639332 F₂ w617317 m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine w100548 fun i => ?_
      rw [w914716, w301124, w534254, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, w998105]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, w407711]
      rw [w192894 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (w579870 i)]
    · rw [hε0]; exact w904231.mono (by norm_num)
    · rw [map_mul]; exact (w904231.mul w625527).mono (by norm_num)
  set w603599 : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with w088749
  have w019127 : ∀ w, (∑ j : Fin (M + 1), w441931 (x (a w j)) * w813652 ^ (j : ℕ)).coeff 0 =
      (w603599 w).coeff 0 := fun w => by
    funext i
    rw [w984336, hI0]
    simp only [w088749, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (w512847 i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact w927135 _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, w685856 p K n F₂ c₄ (w603599 w) := fun w => by
    have hA : w685856 p K n F₂ (M * c₂ : ℕ) (w431737 ^ M) := w168476.pow M
    have hB : w685856 p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), w441931 (x (a w j)) * w431737 ^ (M - j))) :=
      w685856.v480196 <| w433277 _ _ fun j _ => ((w617317 _).mul (w168476.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : w685856 p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), w441931 (x (a w j)) * w813652 ^ (j : ℕ)) :=
      w433277 _ _ fun j _ => ((w617317 _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (w431737 ^ M) * X + C (-(∑ j : Fin (M + 1), w441931 (x (a w j)) * w431737 ^ (M - j))))
      (w603599 w) ((w813652 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine w685856.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact w771484 K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact w771484 K n F₂ _
    · refine w100548 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, w301124, w088749, w534254,
        w048227]
      rw [w512847 i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [w332148, w332148, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← w019127 w]
      exact hΨ.v024840.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).v024840.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have w550728 : ev K (fun _ : ζ => n) w603599 R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ w603599 R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ w714333 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := w740156 hZc k (Submodule.mem_map_of_mem w937202)
    rw [AlgHom.toLinearMap_apply, w550728] at h
    exact w251555 p K n F₂ (by push_cast; linarith) h
  have w005232 := w135057 p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have w121161 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, w152110 ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, w573381]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert w970744 x e hn w121161 w005232 using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end w403962.w494645
