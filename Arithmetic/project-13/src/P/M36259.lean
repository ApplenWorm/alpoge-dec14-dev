import P.M00775

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

section
variable {d n : ℕ}

private theorem w923489 (l : Fin d) : Function.Injective (w520191 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, w573381⟩ h
  have hj : j = j' := congrArg (fun v : v973332 (w158898 d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem w782016 (l : Fin d) (b : v174850 (w158898 d n)) :
    Function.Injective fun I : v174850 (w158898 1 n) => b + mapDomain (w520191 l) I :=
  (add_right_injective b).comp (mapDomain_injective (w923489 l))

private theorem w969625 {l : Fin d} (I : v174850 (w158898 1 n)) {v : v973332 (w158898 d n)}
    (w573381 : v.1.1 ≠ l) :
    mapDomain (w520191 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => w573381 (hu ▸ rfl)

private theorem w966053 {l : Fin d} {e b : v174850 (w158898 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : v174850 (w158898 1 n)} :
    e + mapDomain (w520191 l) J = b + mapDomain (w520191 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : v174850 (w158898 d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (w520191 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have w513829 : J = I := by
    ext u
    have := DFunLike.congr_fun h (w520191 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (w923489 l)] using this
  subst w513829
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem w507943 {K : Type} [Field K] {l : Fin d} {e b : v174850 (w158898 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : v129527 K (w158898 1 n))
    (I : v174850 (w158898 1 n)) :
    (monomial e r * rename (w520191 l) R).coeff (b + mapDomain (w520191 l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum,
      coeff_monomial,
    w966053 he hb]
  by_cases w758808 : e = b
  · simp only [w758808, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [w758808]

private theorem w154706 (l : Fin d) (a : v174850 (w158898 d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (w520191 l) (comapDomain (w520191 l) a (w923489 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases w573381 : v.1.1 = l
  · let u : v973332 (w158898 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : w520191 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at w573381
      subst w573381
      rfl
    simp only [w573381, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (w923489 l), comapDomain_apply]
  · simp only [w573381, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [w969625 _ w573381, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem w168667 {l : Fin d} (z : ℤ) {v : v973332 (w158898 d n)} (w573381 : v.1.1 ≠ l) :
    v159054 _ K (w664217 p K (Pi.single l z)) (X v) = X v := by
  rw [v159054, w695311, Pi.add_apply, w300491.w117707, w664217, Pi.single_eq_of_ne w573381, Int.cast_zero, zero_add, w317477,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem w650429 {l : Fin d} (z : ℤ) {e : v174850 (w158898 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : v159054 _ K (w664217 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v w573381 => by rw [map_pow, w168667 z (he v w573381)]

private theorem w718232 (l : Fin d) (z : ℤ) (R : v129527 K (w158898 1 n)) :
    v159054 _ K (w664217 p K (Pi.single l z)) (rename (w520191 l) R) =
      rename (w520191 l) (v159054 _ K (w664217 p K fun _ => z) R) := by
  have key : (v159054 (w158898 d n) K (w664217 p K (Pi.single l z))).comp (rename (w520191 (n := n) l)) =
      (rename (w520191 (n := n) l)).comp (v159054 (w158898 1 n) K (w664217 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, v159054, v159054, w695311, w695311]
    have hw : WittVector.map (rename (w520191 (n := n) l) :
        v129527 K (w158898 1 n) →ₐ[K] v129527 K (w158898 d n)).toRingHom
        ((w300491.map (C : K →+* v129527 K (w158898 1 n)) (w664217 p K fun _ => z) + w317477 p (w158898 1 n) K :
            w300491 p (Fin 1) _) u.1.1) =
        (w300491.map (C : K →+* v129527 K (w158898 d n)) (w664217 p K (Pi.single l z)) + w317477 p (w158898 d n) K :
            w300491 p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, w300491.w117707, w300491.w117707, w664217, w664217, map_intCast,
          Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, w317477, w317477, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (w520191 l) _
      · exact map_zero (rename (w520191 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem w640534 : w289575 := by
  intro p _ K _ d n l b hb
  let c : v129527 K (w158898 d n) →ₗ[K] v129527 K (w158898 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : v174850 (w158898 1 n) => b + mapDomain (w520191 l) I)
          (w782016 l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : v174850 (w158898 d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : v129527 K (w158898 1 n)),
      c (monomial e r * rename (w520191 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (w520191 l) R).coeff (b + mapDomain (w520191 l) I) = _
    rw [w507943 he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := w154706 l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v w573381
      rw [support_filter, Finset.mem_filter] at w573381
      exact w573381.2
    have w295639 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (w520191 l) (monomial (comapDomain (w520191 l) a (w923489 l).injOn)
            1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [w295639, map_mul, w650429 z hoff, w718232, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem w168226 {Q : v129527 K (w158898 1 n)} {y : w300491 p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ w271546 p _ K 1 0) (hy : Q ∈ w084218 _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra w573381
    have h1 := w606670.1 hQ a ha
    have h2 : (a v : ℝ) * w269440 p v ≤ v957260 p 1 a := by
      rw [v957260, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 w573381
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * w269440 p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (w267481 (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * w269440 p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero w573381)) (w267481 v)
    linarith
  have h0 := (w162881.1 hy) 0 (by simpa [v957260] using hθ.le)
  rw [w379477, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem w256765 {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep} {γ : ℝ}
    (h : Q ∈ w271546 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ w271546 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w294710 ih h

private theorem w820979 {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep} {θ : ℝ}
    (h : Q ∈ w518310 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ w518310 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w545178 ih (w910113.2 fun a ha => (w230301.1 h a ha).le)

theorem w518375 : w180373 := by
  intro w512847 hI hL n M p _ hB K _ _ _ θ Q hθ hQ w494155
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ w892680 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (v973332 (w158898 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine w168226 hθ (w606670.2 fun a _ => ?_) (w494155 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [v957260]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact w168226 hθ (by simpa using hQ) (w494155 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra w307765
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have w595136 : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ w595136, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have w374197 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have w223827 : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have w319412 : x - 1 < δ := Nat.sub_one_lt_floor x
  have w591162 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have w884442 : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have w646079 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast w223827.trans (h1.trans (w374197.le.trans (h2.trans w591162)))
  have w609581 : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left w319412 (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← w374197]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : w892680 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [w892680, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ w271546 p _ K 1 (γ : ℝ) := by
    refine w606670.2 fun a ha => (w606670.1 (w256765 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := w591162
  obtain ⟨ρ, R, hρ, w221876, hRs, w465604, w914978⟩ :=
    w512847 p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ w307765) hQi hδ1 w646079 w609581 hp
  refine w221876 (hL p K m (w892680 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine w606670.2 fun a ha => (w606670.1 w914978 a ha).trans ?_
    have w760697 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ w892680 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (w158898 1 (m + 1)) (w664217 p K ω)) with hq
    have w494450 : Q ^ i ∈ w084218 _ K (w664217 p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact w820979 (Submodule.mem_comap.1 (w494155 ω hω)) hi1
    have w468990 : ∀ c : ℝ, c ≤ i * θ → w652669 p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((w162881.1 w494450) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left w223827 w595136.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := w374197
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (w468990 _ hc) w465604
    exact w162881.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end w439130.w846084

end

end
