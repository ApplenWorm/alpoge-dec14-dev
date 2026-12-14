module
public import P.M36059
public import P.M57812

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [w523590 k L] {z t : L}

theorem w554315 (hz : w903725 k z) {P : v921748 k L} {f : L} (hf : P.1 f ≤ 1) :
    P.1 (w093574 k z f) ≤ WithZero.exp (w963748 k z P) := by
  rw [w534764 hz (w847504 P) f, map_mul, w191180 hz P]
  exact mul_le_of_le_one_right' (w182509 P hf)

private theorem w391324 (hz : w903725 k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ w169090 (w963748 k z)) {P : v921748 k L} (hP : P.1 t ≤ 1) :
    ∃ a ∈ w557198 k t, P.1 a = 1 ∧ ∃ c ∈ w557198 k t, ∃ b ∈ w557198 k t,
      a * h = c * w093574 k z b := by
  classical
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨1, one_mem _, map_one _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨m₀, hm₀⟩ := w141631 ht hP
  obtain ⟨b, hbL, -, hb1, -⟩ := hm₀ m₀ le_rfl ∅
  have w203463 : b ∈ w557198 k t := ((w877022 t0 m₀).1 hbL).1
  obtain ⟨w738959, -⟩ := w559259 hz hb1
  have hdb := (w559259 hz hb1).2
  obtain ⟨w, w291673⟩ : ∃ w, w * w093574 k z b = h := ⟨_, div_mul_cancel₀ h w738959⟩
  have w579066 : w ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← w291673, zero_mul])
  have hwP : 0 ≤ P.v121985 w := by
    have h1 := (w904456 h0).1 hh P
    rw [← w291673, P.v232594 w579066 w738959, hdb] at h1
    omega
  have hH : 0 < ((w269440 k t)⁻).degree := w841454 ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (w236986 k L : ℤ) + ((w269440 k w)⁻).degree ≤ m :=
    ⟨2 * w236986 k L + ((w269440 k w)⁻).degree.toNat, by
      have := Int.self_le_toNat ((w269440 k w)⁻).degree
      push_cast
      linarith⟩
  have w795580 : 2 * (w236986 k L : ℤ) ≤ (m • (w269440 k t)⁻ - (w269440 k w)⁻).degree := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * ((w269440 k t)⁻).degree :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
    linarith
  obtain ⟨a, w073567, a0, w745873⟩ := w370199 w795580 {P}
  have w170368 := w745873 P (Finset.mem_singleton_self P)
  have w203611 : (w269440 k w)⁻ P = 0 := by rw [w984282, max_eq_right (by omega)]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, w354703.2 hP, w203611, smul_zero,
    sub_zero, neg_zero] at w170368
  have w331107 : a ∈ w169090 (m • (w269440 k t)⁻) := w916034 (sub_le_self _ (negPart_nonneg _)) w073567
  have w259854 : a * w ∈ w169090 (m • (w269440 k t)⁻) := by
    refine (w904456 (mul_ne_zero a0 w579066)).2 fun Q => ?_
    have h1 := (w904456 a0).1 w073567 Q
    rw [Finsupp.sub_apply, w984282] at h1
    rw [Q.v232594 a0 w579066]
    have h2 := le_max_left (-Q.v121985 w) 0
    omega
  refine ⟨a, ((w877022 t0 m).1 w331107).1, by rw [P.w719894 a0, w170368, neg_zero,
    WithZero.exp_zero], a * w, ((w877022 t0 m).1 w259854).1, b, w203463, ?_⟩
  rw [mul_assoc, w291673]
theorem w411938 (hz : w903725 k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ w169090 (w963748 k z)) : ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ w557198 k t) ∧
      (∀ i, b i ∈ w557198 k t) ∧ h = ∑ i, a i * w093574 k z (b i) := by
  classical
  let A := w557198 k t
  let N : Submodule A L := Submodule.span A (w093574 k z '' (A : Set L))
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A L h)
  have key (P : v921748 k L) (hP : P.1 t ≤ 1) : ∃ a ∈ I, P.1 (a : L) = 1 := by
    obtain ⟨a, ha, w350689, c, hc, b, hb, e⟩ := w391324 hz ht hh hP
    refine ⟨⟨a, ha⟩, ?_, w350689⟩
    change (⟨a, ha⟩ : A) • h ∈ N
    have e' : (⟨a, ha⟩ : A) • h = (⟨c, hc⟩ : A) • w093574 k z b := e
    rw [e']
    exact N.smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have htA : t ∈ A := fun _ hP => hP
  have hI : I = ⊤ := by
    by_contra w713276
    obtain ⟨P₀, hP₀⟩ := w141057 ht (0 : k)
    obtain ⟨a₀, ha₀, w540988⟩ := key P₀ (by simpa using hP₀.le)
    have hbot : I ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at ha₀
      rw [ha₀] at w540988
      simp at w540988
    obtain ⟨P, w239323, w903072⟩ := w990304 A I hbot w713276
    obtain ⟨a, ha, w350689⟩ := key P (w239323 t htA)
    exact (w903072 a ha).ne w350689
  have h1 : h ∈ N := by
    have h2 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h2
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hbg using fun i => (g i).2
  refine ⟨n, fun i => f i, b, fun i => (f i).2, hb, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbg i]
  rfl

end w439130.w250134
