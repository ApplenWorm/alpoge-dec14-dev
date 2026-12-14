import P.M58924
import P.M36488
import P.M65540
import P.M81692

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w439130.w611278.w960567 w277889

open private w401746 w077515 w549382 w500746 w167911 from P.M16846

variable {g M : ℕ}

private theorem w409775 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) {O : Subring ℂ}
    (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O) (f : Option (Fin g) → w529675 (Fin g) M) {P₀ : w312489 g} (h₀ : w421579 P₀.1) :
    ∃ (S : Type) (_ : Fintype S) (X : w650972 (Sym2 (Fin g) ⊕ Fin g) (w529675 (Fin g) M) (w529675 (Fin g) M) (w529675 (Fin g) 2) S
      8 (4 * (g + 1))), X.v686540 (w563413 g M) ∧ X.Over O ∧ ∃ s : S, ∀ P : w312489 g, w421579 P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = w667951 M P.1 ∧ X.fibre s ξ = w304546 M P.1 P.2 ∧
          X.form s ξ = (M ^ (8 * (g + 1)) : ℕ) * w867325 M f P ^ 4 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  obtain ⟨fin, card⟩ := w401746 (g := g) hM w432204.v223920
  let := Fintype.ofFinite {s : w432204 g M // s.v223920}
  obtain ⟨χ, hχ, ne⟩ := w501563 w814561 w359012 hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := w432204.w280352 (g := g) (M := M)
  obtain ⟨w669257, hR⟩ := w410065 g
  have hC := w956373 g hM (mul_ne_zero two_ne_zero w669257)
  generalize hn : M ^ (8 * (g + 1)) = n
  let W (s : w432204 g M) (P : w312489 g) : ℂ :=
    (of fun i t : Option (Fin g) => s.w581994 P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (w529675 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ s : w432204 g M, w787938 {ξ | w421579 (w517456 M ξ).1} (w563413 g M) fun ξ =>
      w759223 (w175881 g M) ξ ^ (4 * (g + 1)) * (n * W s (w517456 M ξ) ^ 4) := fun s => by
    have k := s.w691111 hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin, hn] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold w563413; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : w432204 g M) ξ, w619606 M (2 * w697047 g) (w517456 M ξ) →
      (∀ r t, ‖s.w581994 (w517456 M ξ) r t‖ ≤ w563413 g M) ∧
        ‖n * W s (w517456 M ξ) ^ 4‖ ≤ w563413 g M := fun s ξ hξ => by
    have k := fun r t => (w077515 hM s _ r t).trans_le (hC _ (w619606.v458770 (mul_ne_zero two_ne_zero w669257) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * w697047 g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ w563413 g M := by
      rw [← hn]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * w697047 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : w432204 g M} {P Q Z}, s.w891620 P Q → t.w891620 P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.w581994 Q (.inl a) (.inl (.inl false))) = c • (fun a => t.w581994 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.w581994 Q (.inr b) (.inl (.inl true))) = d • (fun b => t.w581994 Z (.inr b) (.inl (.inl true))) ∧
      n * W s Q ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) * (n * W t Z ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.v080867 (.inl a) false).symm.trans (h₃.v080867 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.v080867 (.inr b) true).symm.trans (h₃.v080867 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← h₃.v288850 f, h₁.v288850 f,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : w650972 (Sym2 (Fin g) ⊕ Fin g) (w529675 (Fin g) M) (w529675 (Fin g) M) (w529675 (Fin g) 2)
      {s : w432204 g M // s.v223920} 8 (4 * (g + 1)) :=
    { domain := {ξ | w421579 (w517456 M ξ).1}
      reduced := {ξ | w757441 M (w517456 M ξ)}
      base := fun s ξ a => s.1.w581994 (w517456 M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.w581994 (w517456 M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * W s.1 (w517456 M ξ) ^ 4
      denominator := w175881 g M
      w013419 := χ
      isOpen := w316001
      isPreconnected := w105603
      w633720 := fun ξ hξ => (w757441.reduced hξ).w499241
      w270036 := fun ξ hξ t ht => w855370 hξ ht
      w102492 := fun s a => ⟨_, by simpa using s.1.w037220 hM (.inl a) false⟩
      w158924 := fun s b => ⟨_, by simpa using s.1.w037220 hM (.inr b) true⟩
      w400264 := fun s => ⟨_, ex s.1⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨w005195, rfl⟩ := w490696 hM k₁.1
        exact ⟨w005195, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := w811406 hM h₂ h₁
        obtain ⟨w005195, rfl⟩ := w490696 hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, w005195, k₂, both h₃ k₃⟩
      upper := ⟨M ^ 2 * (4 * g + 8) * w697047 g, w563413 g M,
        {ξ | w619606 M (2 * w697047 g) (w517456 M ξ)}, fun ξ hξ => (hR M hM _ hξ).v863677 w669257,
        fun ξ hξ => w619606.v458770 (mul_ne_zero two_ne_zero w669257) hξ, fun ξ hξ B hB t ht => (hR M hM _ hξ).shift w669257 hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (w757441.reduced hξ).w801792 hL
        obtain ⟨b, hb⟩ := w757441.w801792 hξ hL
        obtain ⟨a, rfl⟩ := s.1.w088344 a
        obtain ⟨b, rfl⟩ := s.1.w152155 b
        exact ⟨⟨a, ha.trans_eq (w500746 hM _ (w757441.reduced hξ).w499241 a).symm⟩, b,
          hb.trans_eq (w077515 hM s.1 (w517456 M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := w683259 (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, w550184 hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.w537560 χ hχ (v422919 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((w500746 hM _ (w757441.reduced hξ).w499241 _).trans_le
          ((w757441.reduced hξ).w233724 hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * w090844 (w517456 M ξ).1)]
      w586958 := by
        obtain ⟨ξ, rfl⟩ := w490696 hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (w549382 hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      w232633 := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [w977163] at hc hd
        refine w041477 hM ((w757441.reduced hξ).w271547 hL
          (w433020 v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.w088344 b
          exact w167911 h4 (s.1.w033751 (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.w152155 b
          exact w167911 h4 (s.1.w033751 (.inr a)) (hd a) }
  have two : (g + 2) ^ 2 + 2 * g ≤ w563413 g M := le_trans (by nlinarith [Nat.zero_le (M ^ 2 + M)])
    (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold w563413; omega)
  have sized : X.v686540 (w563413 g M) :=
    { card := ⟨by omega, by unfold w563413; omega, by unfold w563413; omega, by
        rw [← Nat.card_eq_fintype_card, w563413]; omega⟩
      degree := le_trans (b := g * M ^ 2) (by simp [X, w175881, Finsupp.degree_eq_sum])
        (by unfold w563413; omega)
      base := fun s a => by simpa using (s.1.w037220 hM (.inl a) false).mono (B := w563413 g M) (by omega)
      fibre := fun s b => by simpa using (s.1.w037220 hM (.inr b) true).mono (B := w563413 g M) (by omega)
      form := fun s => ex s.1
      upper := fun ξ hξ B hB t ht => by
        have k := (hR M hM _ hξ).shift w669257 (le_trans (by unfold w563413; omega) hB) ht
        exact ⟨w619606.v458770 (mul_ne_zero two_ne_zero w669257) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  have inside : X.Over O :=
    { base := fun s a => by simpa using s.1.w070338 hO (.inl a) false
      fibre := fun s b => by simpa using s.1.w070338 hO (.inr b) true
      form := fun s => by
        have k := s.1.w835024 hO (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
        simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          hn] at k
        exact k }
  refine ⟨_, _, X, sized, inside, ⟨o, o₁⟩, fun P hP => ?_⟩
  obtain ⟨ξ, rfl⟩ := w490696 hM hP.1
  refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

private theorem w847651 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (b : w529675 (Fin g) M) :
    Differentiable ℂ fun z => w304546 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.w499379.v159054 h (v749107 b)
  obtain ⟨P, hP⟩ := h.w867373
  have e : (fun z => w304546 M Ω z b) = fun z => w855666 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    have e := congrFun (w177509 (P := (Ω, w443008 Ω a)) h b) (.inl (.inl true))
    simp only [w899672, w457676, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, w393588,
      w485562, one_mul] at e
    have e' := (w284339 h.1 (v749107 b) a).symm.trans (f₂ a)
    rw [ofReal_one, one_mul] at e'
    rw [hP, e, mul_left_cancel₀ (w384488 _) e']
  rw [e]
  exact f₁.const_mul _

private theorem w619829 {τ : Matrix (Fin g) (Fin g) ℂ} (h : w137641 τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → w935068 g M) :
    w867325 M f (τ, z) = w938599 M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (w304546 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => w304546 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, w938599, ← e, w867325]
  congr 1
  ext s t
  cases t with
  | none => simp [w899672, w457676]
  | some j =>
    have d := ((w847651 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, w899672, w457676, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem w380316 :
    w205661 w543411 w965672 := by
  intro g
  refine ⟨by unfold w543411 w493923; positivity, fun M hM hd => ⟨Nat.factorial_pos _, fun f => ?_⟩⟩
  have le : 4 * w493923 g ≤ M := Nat.le_of_dvd hM hd
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ h4
  generalize exp (2 * Real.pi * I / (4 * M ^ 2 : ℕ)) = ζ at hζ
  have key : w865603 (w009558 g M) (w742928 (w179957 g M) * (4 * M ^ 2) * 4 ^ g * 4)
      {d : w312489 g × ℂˣ × ℂˣ | w137641 d.1.1}
      (fun d => Sum.elim (fun c => (d.2.1 : ℂ) * w667951 M d.1.1 c)
        fun c => (d.2.2 : ℂ) * w304546 M d.1.1 d.1.2 c)
      fun d => d.2.1 ^ 2 * d.2.2 ^ (g + 1) * w867325 M f d.1 := by
    rcases Set.eq_empty_or_nonempty {P : w312489 g | w137641 P.1} with e | ⟨P₀, h₀⟩
    · refine ⟨1, 1, one_ne_zero, Nat.succ_le_of_lt ?_, by simp, by simp,
        fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
      unfold w009558 w410792
      positivity
    have := NeZero.mk h4
    obtain ⟨S, _, X, hA, hO, s, hX⟩ := w409775 (by omega) ((dvd_mul_right _ _).trans hd)
      (O := (Algebra.adjoin ℤ {ζ}).toSubring) (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) i) f h₀
    refine w865603.w186470 (pow_ne_zero _ hM.ne') four_ne_zero ((X.w149695 hA h4 hζ.pow_eq_one hO (by omega)
      (by omega) (e := 4 ^ g) (by positivity) ?_ s).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
      omega
    · obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX P hP
      refine ⟨(ξ, c, d), hξ, ?_, fun r => by simp only [e₁, e₂, MvPolynomial.aeval_X]⟩
      simp only [e₃]
      ring
  obtain ⟨q, h₁, h₂, h₃⟩ := key.w153105
  refine ⟨q, h₁, h₂, fun τ z s t hτ => ?_⟩
  rw [← w619829 hτ]
  exact h₃ ((τ, z), s, t) hτ

end w595962
