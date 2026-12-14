import P.M70543
import P.M30335
import P.M46320
import P.M06344
import P.M76659
import P.M08303
import P.M27034

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889

variable {g M : ℕ}

private theorem w512720 (hM : M ≠ 0) : Finite (w432204 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (w529675 (Fin g) M → w529675 (Fin g) M) × (w529675 (Fin g) M → w529675 (Fin g) M) ×
    (w057356 g M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ))) (fun s => (s.left, s.right,
      fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.w033751 b)⟩)) fun s t e => ?_
  exact w432204.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    (funext fun b => congrArg Subtype.val (congrFun (congrArg (·.2.2) e) b))

private theorem w077515 (hM : M ≠ 0) (s : w432204 g M) (P : w312489 g) (r : w057356 g M)
    (t : w414299 g) : ‖s.w581994 P r t‖ = ‖w899672 M P (r.map s.left s.right) t‖ := by
  rw [w432204.w581994, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.w033751 r) (by positivity),
    one_mul]

private theorem w549382 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (b : w529675 (Fin g) M) :
    ‖w667951 M Ω b‖ = ‖w385834 Ω (v749107 b)‖ := by
  rw [w360781 h.1, norm_mul, norm_eq_one_of_pow_eq_one (w864774 b) (by positivity),
    one_mul]

private theorem w500746 (hM : M ≠ 0) (s : w432204 g M) {P : w312489 g} (h : w421579 P.1)
    (a : w529675 (Fin g) M) : ‖s.w581994 P (.inl a) (.inl (.inl false))‖ = ‖w385834 P.1 (v749107 (s.left a))‖ :=
  (w077515 hM s P (.inl a) (.inl (.inl false))).trans (w549382 hM h (s.left a))

private theorem w167911 {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem w927093 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → w057356 g M) (u : ι → w414299 g) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hf : (Finset.univ.filter fun i => (f i).isRight).card = m)
    (law : ∀ (s : w432204 g M) c d P Q, s.w833965 c d P Q →
      (of fun i j => w899672 M P (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (of fun i j => s.w581994 Q (f i) (u j)).det ^ 4) :
    w479332 M k m fun P => (of fun i j => w899672 M P (f i) (u j)).det := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have := w512720 (g := g) hM
  have := Fintype.ofFinite {s : w432204 g M // s.v223920}
  rcases Set.eq_empty_or_nonempty {P : w312489 g | w137641 P.1} with e | ⟨P₀, h₀⟩
  · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
  obtain ⟨χ, hχ, ne⟩ := w501563 w814561 w359012 hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := w432204.w280352 (g := g) (M := M)
  obtain ⟨R, w669257, hR⟩ := w387607 g
  have hC := w956373 g hM (mul_ne_zero two_ne_zero w669257)
  generalize ((3 ^ ((g + 4) * (2 * R)) * 4 ^ g : ℕ) : ℝ) = C at hC
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card ι) := ⟨_, rfl⟩
  have both : ∀ {s t : w432204 g M} {P Q Z}, s.w891620 P Q → t.w891620 P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.w581994 Q (.inl a) (.inl (.inl false))) = c • (fun a => t.w581994 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.w581994 Q (.inr b) (.inl (.inl true))) = d • (fun b => t.w581994 Z (.inr b) (.inl (.inl true))) ∧
      n * (of fun i j => s.w581994 Q (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (n * (of fun i j => t.w581994 Z (f i) (u j)).det ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.v080867 (.inl a) false).symm.trans (h₃.v080867 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.v080867 (.inr b) true).symm.trans (h₃.v080867 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← law _ _ _ _ _ h₃, law _ _ _ _ _ h₁,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : w650972 (Sym2 (Fin g) ⊕ Fin g) (w529675 (Fin g) M) (w529675 (Fin g) M) (w529675 (Fin g) 2)
      {s : w432204 g M // s.v223920} (4 * k) (4 * m) :=
    { domain := {ξ | w421579 (w517456 M ξ).1}
      reduced := {ξ | w757441 M (w517456 M ξ)}
      base := fun s ξ a => s.1.w581994 (w517456 M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.w581994 (w517456 M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * (of fun i j => s.1.w581994 (w517456 M ξ) (f i) (u j)).det ^ 4
      denominator := w175881 g M
      w013419 := χ
      isOpen := w316001
      isPreconnected := w105603
      w633720 := fun ξ hξ => (w757441.reduced hξ).w499241
      w270036 := fun ξ hξ t ht => w855370 hξ ht
      w102492 := fun s a => ⟨_, by simpa using s.1.w037220 hM (.inl a) false⟩
      w158924 := fun s b => ⟨_, by simpa using s.1.w037220 hM (.inr b) true⟩
      w400264 := fun s => ⟨_, hf ▸ hn ▸ s.1.w691111 hM f u⟩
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
      upper := by
        refine ⟨M ^ 2 * (4 * g + 8) * R, max C (n * ((Fintype.card ι).factorial • C ^ Fintype.card ι) ^ 4),
          {ξ | w619606 M (2 * R) (w517456 M ξ)}, fun ξ hξ => (hR M hM _ hξ).v863677 w669257,
          fun ξ hξ => w619606.v458770 (mul_ne_zero two_ne_zero w669257) hξ,
          fun ξ hξ B hB t ht => (hR M hM _ hξ).shift w669257 hB ht, fun s ξ hξ => ?_⟩
        have k : ∀ r t, ‖s.1.w581994 (w517456 M ξ) r t‖ ≤ C := fun r t =>
          (w077515 hM _ _ r t).trans_le (hC _ (w619606.v458770 (mul_ne_zero two_ne_zero w669257) hξ) hξ _ _)
        refine ⟨fun a => le_max_of_le_left (k _ _), fun b => le_max_of_le_left (k _ _), le_max_of_le_right ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr
        exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _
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
  refine w135217.w186470 (n := n) (hn ▸ pow_ne_zero _ hM) four_ne_zero
    ((X.w091992 (by omega) (by omega) ⟨o, o₁⟩).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
  obtain ⟨ξ, rfl⟩ := w490696 (P := P) hM hP.1
  refine ⟨(ξ, c, d), hP, ?_, fun r => ?_⟩
  · simp only [X, o₂]
    ring
  · rw [MvPolynomial.aeval_X]
    cases r <;> simp only [X, o₂] <;> rfl

end w595962
