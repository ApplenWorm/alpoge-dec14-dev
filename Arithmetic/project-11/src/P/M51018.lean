import P.M25305
import P.M43541
import P.M30502
import P.M71140
import P.M59768

section

noncomputable section
namespace w403962.w820376.v625783
open NumberField IsDedekindDomain w820376.w552837
  w820376.w262670

namespace w562111

open w166845

theorem w456593 {F : Type} [Field F] [NumberField F] {P : w759676.w897378 F} {q q' : ℕ} (h
    : w759676.v367619 P q)
    (h' : w759676.v367619 P q') :
    q = q' := by
  by_contra w713276
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 w713276)
  obtain ⟨u, u', w391890⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← w391890]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem w613759 (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : w759676.w897378 F, w759676.v367619 P q ∧ w759676.w481559 P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | w759676.v367619 P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (w456593 hq hq')
  · rintro q ⟨P, hP, w713276⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro w916552
    apply w713276
    rw [w262670.w703763.w451696 P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem w525658 {L : Type} [Field L] [NumberField L] {y : L} {w :
    w759676.w897378 L}
    {q : Nat.Primes}
    (hw : w759676.v367619 w q) (hq : q ∉ w262670.w129381.w741050 y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← w262670.w129381.w951868]
  by_contra h
  exact hq ⟨w262670.w129381.w075542 g w, w262670.w129381.w248767 g hw,
      h⟩

theorem w066030 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (w506582 x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (w506582 x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem w160370 {F : Type} [Field F] [NumberField F] (P : w759676.w897378 F) (q : ℕ) (x₀ :
    F) :
    w502028 P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (w759676.w481559 P (q : F) : ℝ) else 1 := by
  unfold w502028
  split_ifs <;> rfl

theorem w584725 {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem w418271 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have w110434 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem v187705 {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem w151716 {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (w146431 : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have w657298 : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have w107451 : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast w146431
    linarith
  have w573381 : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast v187705 hq d
  have hK := w418271 hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← w657298]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have w961853 : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' w107451 hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul w573381 w107451 hlq.le (by linarith)
  have w823203 : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have w748634 : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul w823203 t2 (mul_nonneg w961853 hlq.le) (by positivity)
  have w874698 : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul w823203 hK hK0 (by positivity)
  have w223204 : (1 : ℝ) ≤ d * d := by nlinarith
  have w469865 : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left w223204 (by positivity)
      _ = d ^ 4 := by ring
  have w999239 : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem v159485 {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (w006416 d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := w418271 hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have w688553 : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have w042049 : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have w182631 : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have w694113 : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine w688553.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have w490760 : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have w087246 : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left w490760 5
    have w105579 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have w358612 : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold w006416
  exact_mod_cast key

end w562111

open w562111 w166845 in
theorem w439308 : w562111 := by
  intro w927910 hSM w432643 w406982 w274997 w467323 hCA w261986 w528673 w180920 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli w691869 hsym
  have w124573 : w145273 d s e x₀ v x V := ⟨hd, hx0, hx1, hli, w691869, hsym⟩
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have w361782 : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := w927910 F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := w691869 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (w506582 x₀ (fun a => σ (A a)) v).det
  have w646646 : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have w591501 : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (w506582 x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [w432643 F L d s x₀ (ψ g) C v]
    exact congrArg _ (w066030 x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have w998494 : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 w646646
  have w008728 : ∀ g, (w506582 x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (w506582 x₀ (ψ g) v).det = g M from w066030 x₀ (fun a => σ (A a)) v g]
    exact w998494 g
  have w098118 : ∀ q : Nat.Primes, ∃ w : w759676.w897378 L, w759676.v367619 w q :=
      fun q => w262670.w129381.w141057 q.2
  choose w hw using w098118
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have w787427 :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          w262670.w129381.w171239 (ψ g a) (hw q)
  choose P hP using w787427
  have w732630 : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, w262670.w129381.w741050 (σ (A a) x₀) ∪
      w262670.w129381.w741050
          (1 - σ (A a) x₀)) ∪ w262670.w129381.w741050 M ∪
      {q : Nat.Primes | ∃ Q : w759676.w897378 F, w759676.v367619 Q q ∧ w759676.w481559
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (w262670.w129381.w406155 (w732630 a)).union
            (w262670.w129381.w406155 (hσ1 a))).union
      (w262670.w129381.w406155 w646646)).union (w613759 F)
  obtain ⟨S, w677583⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ w262670.w129381.w741050 (σ (A a) x₀) ∧
      q ∉ w262670.w129381.w741050 (1 - σ (A a) x₀)) ∧ q ∉
          w262670.w129381.w741050 M ∧ ∀ Q : w759676.w897378 F,
              w759676.v367619 Q q →
          w759676.w481559 Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (w677583 ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (w677583 ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have w699195 := fun q : Nat.Primes => w820376.w930170.w854553 L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨w525658 (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact w525658 (hw q) ((hoff q hq).2.1 a).2 g
  let w013419 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, w759676.w173320 (w759676.w397832 (w q) q) (g (σ (A a) x₀))
  let w630835 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, w502028 (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let w097175 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => w759676.w397832 (w q) q (g M)
  let w891779 : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, w759676.w173320 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let m768693 : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, w868657 q x ((C * V) a)) → w013419 q g - w630835 q g - w097175 q g ≤ padicValRat q C.det := by
    intro q g C hC w119982
    have hb : w013419 q g - w630835 q g ≤ w759676.w397832 (w q) q (w506582 x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := w406982 F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C w124573 (hw q) hq (hP q g)
            (w008728 g) hC w119982
        simp only [w630835, ite_eq_left hq, w013419, ← Finset.sum_sub_distrib]
        exact this
      · have := w274997 F L ι d s e x₀ v x V (ψ g) (w q) q C w124573 (hw q) (w008728 g) hC w119982
        simp only [w630835, ite_eq_right hq, w013419]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [w591501, (w699195 q).2.1 _ _ hC' (w998494 g), (w699195 q).1 _ hC] at hb
    simp only [w097175]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      w891779 g - K - m768693 g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC w387345
    have := w467323 F L ι d s e x₀ v x V (ψ g) τ C w124573 (w008728 g) hC w387345
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (w998494 g))
    rw [w591501, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [w891779, m768693]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (w013419 q g - w630835 q g - w097175 q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (w891779 g - K - m768693 g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q w119982 => ?_, fun w387345 => ?_⟩⟩
  rotate_left
  · by_cases w569101 : q ∈ S
    · simp only [o, ite_eq_left w569101]
      exact w584725 _ fun g => hloc q g C hC w119982
    · simp only [o, ite_eq_right w569101]
      have h := hloc q 1 C hC w119982
      obtain ⟨w146431, -, hMq, w092302⟩ := hoff q w569101
      have hc : w013419 q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q w569101 1 a
        have h0 := ((w699195 q).2.2 _ ((map_ne_zero _).2 (w732630 a))).2.1 hu.1
        have h1 := ((w699195 q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [w759676.w173320, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : w630835 q 1 = 0 := by
        simp only [w630835, ite_eq_left w146431]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have w257393 : w759676.v367619 (P q 1 a) q := ⟨q.2,
            (w262670.w129381.w058162 _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (w262670.w129381.w058162 _ q).2 (hw q).2))⟩
        have w961853 : (P q 1 a).valuation F x₀ = 1 :=
            (w262670.w129381.w078073 hPa hx0).2 (hunit q w569101 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (w262670.w129381.w078073 hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q w569101 1 a).2
        rw [w160370, ite_eq_left ⟨w961853, hv1⟩, w092302 _ w257393]
        simp
      have hm : w097175 q 1 = 0 := by
        simp only [w097175, AlgEquiv.one_apply]
        exact w262670.w129381.w336938 (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact w584725 _ fun g => hinf g C hC w387345
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        w262670.w166845.v333875 S
            (fun q g => w013419 q g - w630835 q g - w097175 q g) (fun g => w891779 g - K - m768693 g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [w262670.w166845.v333875, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : w262670.w166845.v333875 S
        (fun q g => w013419 q g - w630835 q g - w097175 q g) (fun g => w891779 g - K - m768693 g) =
        w262670.w166845.v333875 S w013419 w891779 - ∑ q ∈ S, ∑ g, w630835 q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          w262670.w166845.v333875 S w097175 m768693 := by
      simp only [w262670.w166845.v333875, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((w351061.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        w262670.w166845.v333875 S w013419 w891779 := by
      have he : w262670.w166845.v333875 S w013419 w891779 = ∑ a,
          w262670.w166845.v333875 S
              (fun q g => w759676.w173320 (w759676.w397832 (w q) q) (g (σ (A a) x₀)))
          (fun g => w759676.w173320 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← w262670.w166845.w329693 S Finset.univ
            (fun a q g => w759676.w173320 (w759676.w397832 (w q) q) (g (σ (A a) x₀)))
          (fun a g => w759676.w173320 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [w013419, Finset.sum_apply]
        · funext g
          simp [w891779, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (w351061.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          w262670.w166845.v333875 S
              (fun q g => w759676.w173320 (w759676.w397832 (w q) q) (g (σ (A a) x₀)))
            (fun g => w759676.w173320 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((w351061.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (w351061.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, w630835 q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            w502028 (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := w180920 w528673 L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [w160370]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, w630835 q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                w502028 (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [w630835, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                w502028 (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                w502028 (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, w630835 q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have w146431 := (Finset.mem_filter.1 hq).2
              simp only [w630835, ite_eq_right w146431, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (w151716 w110546 w361782 q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : w262670.w166845.v333875 S w097175 m768693 = 0 := by
      have := w262670.w166845.w620624 w τ id M S fun q hq g => by
        rw [id, ← w262670.w129381.w797699]
        exact w262670.w129381.w336938
            (w262670.w129381.w248767 g (hw q)) (hoff q hq).2.2.1
      rw [w261986 L w τ M hw w646646, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (v159485 w110546 w361782) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end w403962.w820376.v625783
