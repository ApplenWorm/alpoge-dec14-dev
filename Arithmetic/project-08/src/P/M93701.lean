import P.M00775

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem w168226 {Q : v129527 K (w158898 1 n)} {y : w300491 p (Fin 1) K} {θ : ℝ} (hθ : 0 < θ)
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
  rw [w379477, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem w256765 {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep} {γ : ℝ} (h : Q ∈ w271546 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ w271546 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w294710 ih h

private theorem w820979 {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep} {θ : ℝ} (h : Q ∈ w518310 p dep K 1 θ) {k : ℕ}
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
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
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
