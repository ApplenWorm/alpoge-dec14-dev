import P.M88224
import P.M98608
import P.M07807

namespace w595962

open w242173.K Matrix Module NumberField Height w807688 MvPolynomial

variable {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {g k m n B : ℕ} {F : w683817 A e g}
  {X : v748001 g k (w300491 A (e.comp (algebraMap K w340002))) (w807688.v050344 (e '' K))} {ω c : ℂ}

theorem w823227 (frames : w506796) (linear : v314152) (w122139 : w299474)
    (w341542 : w176208) (cover : F.v372544 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n) (hK : finrank ℚ K ≤ n)
    (w420516 : ∀ z ∈ K, w992508 n z) (good : w205631 g n A) (c₀ : c ≠ 0) (h : X.v149832 (w660788 g k) B ω)
    (low : ∀ b, X.w773997 (w660788 g k) B (c • X.v414582 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (w660788 g k • x) = 0 → σ (c * X.v414582 b x) = c * X.v414582 b x)
    (hD : w419404 b n k B + n * B * (2 * w660788 b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : w838412 g k m, C.v225906 K n ∧ C.v721114 ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.w012522 A ∧ (∀ a, X.map (w502884 (w561525.up a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, v779970 (16 * k) X.Ω (v422919 (w019135 g k) (w561525.up l)) a = c⁻¹ * e (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : w660788 g k ≠ 0 := by
    unfold w660788 w100696
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := v748001.w401965 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.w039242
  obtain ⟨A', ch, iso, origin, points⟩ := w144128 frames linear cover s model fun i => (hψ i).w363672
  have zero : X.map (w660788 g k • 0) = 0 := by simp
  choose o ho using fun i => w709096 (K := K) e ((hψ i).low 0 zero).v021012 fun σ => by
    simpa using s.w192247 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := w860312 (N := 16 * k) (by omega) hg
  have T₀ : w019135 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (w660788 g k • v422919 (w019135 g k) l) = 0 := by
    rw [v422919, show w660788 g k = k * w019135 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (w019135 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀), X.exponent]
  obtain ⟨L₀, _, -, w157829, mem⟩ := w921414 e h.low.v021012 h.orbit
  obtain ⟨L, _, le, deg, table⟩ := X.w448773 (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).v021012 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).v021012 fun σ q =>
    ((s.w192247 σ i).w293580 M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.w340495 M₀ dvd_rfl h hψ
  have t0 : v422919 (ν := Fin g) (w019135 g k) 0 = 0 := by ext <;> simp [v422919, w502884]
  have w814753 (a : w529675 (Fin g) 8) (a') (q : w561525.up a' = (2 * k) • w561525.up a) : e (w 0 a') = c * w071700 8 X.Ω a := by
    have : v749107 a' = v749107 a := by
      rw [w561525.w971033, w561525.w971033, q, ← natCast_zsmul, w561525.w586524, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, w791820 X.w499241, v159054, sym, w561525.w287139, w071700, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : w529675 (Fin g) 8 => (⟨_, w814753 a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [w561525.up])⟩ : ∃ y, e y = c * w071700 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : w529675 (Fin g) (16 * k * w019135 g k) => v422919 (w019135 g k) (w561525.up l)
  have col (a) (d : w101243 X.map.ker ((16 : ℝ) • v749107 a)) : (e ∘ fun l => w (w561525.up l) a) = c • R (X.v414582 a) :=
    funext fun l => (w₂ _ _).trans (by rw [w791820 X.w499241, v748001.v414582, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (w561525.up l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (w100696 g (16 * k)) → Fin m) → w340002) (z : Fin m → w340002) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : v760179 e y (w071700 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : w529675 (Fin g) (16 * k * w019135 g k)) (a : w529675 (Fin g) k) (ha : X.map (w502884 (w561525.up a)) = 0) (t)
      (q : w561525.up l = (4 * w019135 g k) • (w561525.up a + k • t)) (i j) (γ : v419327 K)
      (p : ∀ P : w207321 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (w561525.up l) / v j (w561525.up l)) = v i (w561525.up l) / v j (w561525.up l) := by
    have z (i) := cover.v144756 (s.w192247 · i) (x := w502884 (w561525.up a + k • t)) (by
      rw [w561525.w240570, ← natCast_zsmul, w561525.w586524, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (w561525.up l)).trans (congrArg _ (by
        rw [q, v422919, ← natCast_zsmul, w561525.w586524, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (w502884 (w561525.up a)) = 0}, fun l => w (w561525.up l), y, fun i l => v i (w561525.up l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [w502884, w561525.up])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.w499241, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_, fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((w122139 K A e g F _ k n y hn k₀ cover.w712860 rep).1 good).1, fun l a ha t q i j =>
        w808694 hn w420516 good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine w976926 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (w341542 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : w101243 X.map.ker ((16 : ℝ) • v749107 a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.w342833 a).1 d, rfl⟩, col a d⟩))
    · rw [v748001.v414582, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine w976926 e (col a ((X.w342833 a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.w223354 a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := w884518.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).v262091) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.w611123 X.w499241 (.mul_right (by decide) _) T₀ (by simp [w019135]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (w814753 a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have w641148 : (m ^ w100696 g (16 * k)) ^ 2 * (w764789 B (w100696 g (16 * k) * w764789 B B) + 1) *
        finrank ℚ K ≤ w419404 b n k B := by
      rw [w419404, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold w764789
        gcongr
    have small : m ≤ w419404 b n k B ∧ n ≤ w419404 b n k B ∧ w764789 B B ≤ w419404 b n k B := by
      have := Nat.le_mul_of_pos_right (w764789 B B) (two_pos.trans_le hn)
      unfold w419404
      omega
    have w499190 : w019135 g k ≤ w660788 b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D := (deg.trans (Nat.mul_le_mul (w157829.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w499190 _)))).trans (hD ▸ le_add_right le_add_self)
    replace len := len.trans ((Nat.le_self_pow two_ne_zero _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans w641148)))
    have hB : w419404 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : w623600 D (e z)) := w124169 (algebraMap L w340002) ⟨z, p⟩ deg
      ((w623600.w443546 (i := e.comp (algebraMap L w340002)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)), fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i => le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ w124169 (algebraMap K w340002) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((w641148.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine w838412.w012522.w206666 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.w499241.w867373
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.w261796 s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.w366776 M₀ dvd_rfl h hψ (e.comp (algebraMap K w340002))
      (fun _ => w709096 e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination w340002 fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q => hz Q q) ((ker _).1 u₀))))

attribute [local irreducible] Computable in
theorem w012578 {β : ℕ → ℕ} (hβ : Computable β) (frames : w506796) (linear : v314152)
    (covers : v665085 β) (w569673 : w894579 β) (w122139 : w299474) (w595605 : w030554)
    (w341542 : w176208) : ∃ q H, Computable q ∧ Computable₂ H ∧ (∀ n, q n ≠ 0) ∧ w591331 β q H := by
  obtain ⟨r, hr, covers⟩ := covers
  obtain ⟨B, hB, w569673⟩ := w569673
  have h₀ : Computable fun x : ℕ × ℕ => β x.1 := hβ.comp .fst
  have h₁ : Computable fun x : ℕ × ℕ => w660788 (β x.1) x.2 := by
    unfold w660788 w100696
    fun_prop
  have h₂ : Computable fun x : ℕ × ℕ => B x.1 (w660788 (β x.1) x.2) := hB.comp .fst h₁
  have h₃ : Computable fun x : ℕ × ℕ => w419404 (β x.1) x.1 x.2 (B x.1 (w660788 (β x.1) x.2)) := by
    obtain ⟨s, hs, e⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = w100696 (β x.1) (16 * x.2) :=
      ⟨_, by unfold w100696; fun_prop, fun _ => rfl⟩
    obtain ⟨u, hu, e'⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = B x.1 (w660788 (β x.1) x.2) :=
      ⟨_, h₂, fun _ => rfl⟩
    obtain ⟨t, ht, e''⟩ : ∃ t : ℕ × ℕ → ℕ, Computable t ∧ ∀ x, t x = w764789 (u x) (u x) :=
      ⟨_, by unfold w764789; fun_prop, fun _ => rfl⟩
    simp only [w419404, ← e, ← e', ← e'']
    unfold w764789
    fun_prop
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ n k, w419404 (β n) n k (B n (w660788 (β n) k)) +
      n * B n (w660788 (β n) k) * (2 * w660788 (β n) k ^ 2) + B n (w660788 (β n) k) = D (n, k) :=
    ⟨_, w217432.w686899.add (w217432.w686899.add h₃ (w217432.w686899.mul (w217432.w686899.mul .fst h₂)
      (w217432.w686899.mul (.const 2) (w217432.w686899.pow h₁ (.const 2))))) h₂, fun _ _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  have h₄ : Computable fun x : ℕ × ℕ => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + (x.2 + D x + D x) := by
    fun_prop
  refine ⟨fun n => (r n).factorial, fun n k => (H (n, k) * H (n, k)) ^ H (n, k) * 2 ^ H (n, k) *
    H (n, k) ^ H (n, k) + H (n, k) + (k + D (n, k) + D (n, k)), by fun_prop, h₄, fun _ => Nat.factorial_ne_zero _,
    fun K _ n A k R ζ hn hd w739387 ⟨d₂, good⟩ k₀ dvd root => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) w739387
  have : NeZero (w019135 (dim A) k) := ⟨by unfold w019135 w100696; positivity⟩
  obtain ⟨e, he⟩ := v219035.1 root
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨Y, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  obtain ⟨j, hj⟩ : (r n).factorial ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : v748001 (dim A) k (w300491 A (e.comp (algebraMap K w340002))) (w807688.v050344 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := w569673 n (w660788 (β n) k) K A e _ F d₁ d₂ hK good _
    (w660788 (dim A) k) X (by unfold w660788 w100696; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, w561058, classes, table⟩ := w823227 (X := X) frames linear
    w122139 w341542 cover d₂ hn hK.1 ((w595605 K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans w739387))
    ⟨le_rfl, good⟩ c₀ h low (eq n k) (eq' (n, k))
  refine ⟨m, C, valid, small, w561058, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he, X.w499241,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, w561525.w586524, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end w595962
