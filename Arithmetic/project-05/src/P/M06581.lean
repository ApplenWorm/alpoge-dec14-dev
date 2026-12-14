import P.M95444
import P.M33389

section

open w403962.v724242 w403962.v050459 w403962.w732699
namespace w595962

open Matrix Module NumberField Height MvPolynomial

variable {K : w158202} [NumberField K] {A : w440208 K} {e : w687479 →+* ℂ} {g k m n B : ℕ}
    {F : w683817 A e g}
  {X : v748001 g k (w511088 A (e.comp (algebraMap K w687479))) (w523151 (e '' K))} {ω c : ℂ}

theorem w823227 (frames : w506796) (linear : v314152)
    (w122139 : w299474)
    (w341542 : w176208) (cover : F.v372544 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (w420516 : ∀ z ∈ K, w992508 n z) (good : w205631 g n A) (c₀ : c ≠ 0)
      (h : X.v149832 (w660788 g k) B ω)
    (low : ∀ b, X.w773997 (w660788 g k) B (c • X.v414582 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (w660788 g k • x) = 0 → σ (c * X.v414582 b x) = c * X.v414582 b x)
    (hD : w419404 b n k B + n * B * (2 * w660788 b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : w838412 g k m, C.v225906 K n ∧
      C.v721114 ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.w012522 A ∧ (∀ a, X.map (w099752 (w881019 a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, v779970 (16 * k) X.Ω (v422919 (w019135 g k) (w881019 l)) a = c⁻¹ * e
          (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : w660788 g k ≠ 0 := by
    unfold w660788 w100696
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    v748001.w401965 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.w039242
  obtain ⟨A', ch, iso, origin, points⟩ :=
    w144128 frames linear cover s model fun i => (hψ i).w363672
  have zero : X.map (w660788 g k • 0) = 0 := by simp
  choose o ho using fun i =>
    w709096 (K := K) e ((hψ i).low 0 zero).v021012 fun σ => by
    simpa using s.w192247 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := w860312 (N := 16 * k) (by omega) hg
  have T₀ : w019135 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (w660788 g k • v422919 (w019135 g k) l) = 0 := by
    rw [v422919, show w660788 g k = k * w019135 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (w019135 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, w157829, mem⟩ := w921414 e h.low.v021012 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.w448773 (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).v021012 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).v021012 fun σ q =>
    ((s.w192247 σ i).w293580 M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.w340495 M₀ dvd_rfl h hψ
  have t0 : v422919 (ν := Fin g) (w019135 g k) 0 = 0 := by ext <;> simp [v422919, w099752]
  have w814753 (a : v892385 (Fin g) 8) (a') (q : w881019 a' = (2 * k) • w881019 a) :
    e (w 0 a') = c * w071700 8 X.Ω a := by
    have : w680086 a' = w680086 a := by
      rw [w881204, w881204, q,
        ← natCast_zsmul, w896139, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, w944069 X.w499241, w360844, w040172, w922061,
      w071700, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : v892385 (Fin g) 8 =>
    (⟨_, w814753 a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [w881019])⟩ : ∃ y, e y = c * w071700 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : v892385 (Fin g) (16 * k * w019135 g k) =>
    v422919 (w019135 g k) (w881019 l)
  have col (a) (d : w101243 X.map.ker ((16 : ℝ) • w680086 a)) :
    (e ∘ fun l => w (w881019 l) a) = c • R (X.v414582 a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [w944069 X.w499241, v748001.v414582, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (w881019 l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (w100696 g (16 * k)) → Fin m) → w687479) (z : Fin m → w687479) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : v760179 e y (w071700 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : v892385 (Fin g) (16 * k * w019135 g k)) (a : v892385 (Fin g) k)
    (ha : X.map (w099752 (w881019 a)) = 0) (t)
      (q : w881019 l = (4 * w019135 g k) • (w881019 a + k • t)) (i j)
        (γ : w115993 K)
      (p : ∀ P : w620177 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (w881019 l) / v j (w881019 l)) = v i (w881019 l) / v j
        (w881019 l) := by
    have z (i) := cover.v144756 (s.w192247 · i) (x := w099752 (w881019 a + k • t)) (by
      rw [w340534, ← natCast_zsmul, w896139, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (w881019 l)).trans (congrArg _ (by
        rw [q, v422919, ← natCast_zsmul, w896139, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (w099752 (w881019 a)) = 0}, fun l => w (w881019 l), y,
    fun i l => v i (w881019 l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [w099752, w881019])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.w499241, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((w122139 K A e g F _ k n y hn k₀ cover.w712860 rep).1 good).1, fun l a ha t q i j =>
        w808694 hn w420516 good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine w976926 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (w341542 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : w101243 X.map.ker ((16 : ℝ) • w680086 a)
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
    have sec := w884518.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).v262091) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.w611123 X.w499241 (.mul_right (by decide) _) T₀ (by
      simp [w019135]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (w814753 a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have w641148 : (m ^ w100696 g (16 * k)) ^ 2 *
      (w764789 B (w100696 g (16 * k) * w764789 B B) + 1) *
        finrank ℚ K ≤ w419404 b n k B := by
      rw [w419404, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold w764789
        gcongr
    have small : m ≤ w419404 b n k B ∧ n ≤ w419404 b n k B ∧
      w764789 B B ≤ w419404 b n k B := by
      have := Nat.le_mul_of_pos_right (w764789 B B) (two_pos.trans_le hn)
      unfold w419404
      omega
    have w499190 : w019135 g k ≤ w660788 b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (w157829.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w499190 _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans w641148)))
    have hB : w419404 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : w623600 D (e z)) := w124169 (algebraMap L w687479) ⟨z, p⟩ deg
      ((w623600.w443546 (i := e.comp (algebraMap L w687479)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ w124169 (algebraMap K w687479) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((w641148.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine w838412.w012522.w206666 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.w499241.w643088
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.w261796 s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.w366776 M₀ dvd_rfl h hψ (e.comp (algebraMap K w687479))
      (fun _ => w709096 e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination w687479 fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end w595962

end

section

open w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open Matrix MvPolynomial w051455

variable {K : w158202} {e : w687479 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : w051455 g q m C (w523151 (e '' K))} {Y' : w051455 g q m' C'
    (w523151 (e '' K))} {c : w838412 g k m}
  {c' : w838412 g k m'}

private theorem w079990 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R')
    (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j,
      y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((w418408.w068900 φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem w585264 {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β]
    (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem w280025 {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : v892385 (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), w881019 l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := w158364 (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show w881019 (0 : v892385 (Fin g) s) = 0 from rfl, zero_add, zero_add,
    natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem w950729 (l : w920138 g k) :
    w278148 l = ((16 * w019135 g k : ℕ) : ℝ)⁻¹ • w099752 (w881019 l) := by
  rw [w278148, v422919, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem w465916 (k₀ : k ≠ 0) (l : w920138 g k) : ∃ l' : w920138 g k,
    (∃ t, w881019 l' = 2 • (w881019 l + (8 * k * w019135 g k) • t)) ∧
      ∀ {m C} [AddCommGroup C] {Γ}
      (Y : w051455 g q m C Γ), q ∣ k →
        Y.cover.map (w278148 l') = Y.cover.map (2 • w278148 l) := by
  obtain ⟨l', t, h⟩ := w280025 (s := 16 * k * w019135 g k)
    (by have := w302028 (g := g) k₀; positivity) (2 • w881019 l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [w165343 k₀ hq h, w950729, two_smul, two_smul, w340534, smul_add]

variable {U : w340506 (Fin g) ≃ₗ[ℝ] w340506 (Fin g)}

private theorem w051455.w920197.congr {U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)}
    (h : Y.w920197 Y' U) {a b : w340506 (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem w051455.w920197.v246168 {U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)}
    (h : Y.w920197 Y' U) {a : w340506 (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def w140197 (k : ℕ) (U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)) :
    Set (w920138 g k × w920138 g k) :=
  {p | (16 * w019135 g k) • Y.cover.map (w278148 p.1) = 0 ∧
    Y'.cover.map (U (w278148 p.1)) = Y'.cover.map (w278148 p.2)}

private theorem w498780 (h : Y.w920197 Y' U) (h' : Y'.w920197 Y U.symm) :
    Prod.swap ⁻¹' w140197 Y Y' k U = w140197 Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.v246168 hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.v246168 hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem w735740 (v : c.v225906 K n) (dvd : q ∣ k) (t : Y.w124139 e c)
    (t' : Y'.w124139 e c')
    {U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)} (h : Y.w920197 Y' U) (w382262 : ∃ G,
      Y.w581457 Y' d (Y.v076777 Y' U) G) :
    c.w231021 c' q d (w140197 Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := w302028 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * w019135 g k) • Y.cover.map (w278148 l) = 0 := by
      rw [← map_nsmul, w950729, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by
        positivity), hx,
        show w099752 (q • x) = q • w099752 x from map_nsmul (w089635 g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := w137186 k₀ dvd (h.v246168 z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := w382262
  choose w hw using fun i => w995284 (hG i)
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  have origin : ∀ i, Y.w817967 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.w817967, w950729,
      show w881019 (0 : w920138 g k) = 0 from rfl,
      w677266, smul_zero]
  obtain ⟨y, hy, y₀⟩ := w079990 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ w140197 Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (w278148 p.1) (w278148 p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.w817967, t'.w817967] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [w585264 _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        w585264 _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [w585264 _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.w817967 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by
    rwa [w585264 _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [w585264 _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    w585264 _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2,
      sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem w309993 (t : Y.w124139 e c) {s : RingAut w687479}
    {σ : w523151 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : w920138 g k}
    (h : Y.action σ (Y.cover.map (w278148 l)) = Y.cover.map (w278148 l')) :
      c.w891620 s l l' := by
  obtain ⟨a, ha⟩ := w107686.1 h
  simp only [t.w817967, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem w838412.w085877 (v : c.v225906 K n) (v' : c'.v225906 K n') (dvd : q ∣ k)
    (t : Y.w124139 e c)
    (t' : Y'.w124139 e c') {U : w340506 (Fin g) ≃ₗ[ℝ] w340506 (Fin g)} (h : Y.w920197 Y' U)
      (h' : Y'.w920197 Y U.symm)
    (w382262 : ∃ G, Y.w581457 Y' d (Y.v076777 Y' U) G) (w502181 : ∃ G,
      Y'.w581457 Y d (Y'.v076777 Y U.symm) G) :
    c.w403563 c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := w302028 (g := g) k₀
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  refine ⟨w140197 Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_,
    w735740 v dvd t t' h w382262, ?_⟩
  · have z : w278148 (0 : w920138 g k) = 0 := by
      rw [w950729, show w881019 (0 : w920138 g k) = 0 from rfl, w677266,
        smul_zero]
    simp [w140197, z]
  · obtain ⟨l, h₁, h₂⟩ := w465916 (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := w465916 (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := w475140 e s.1
    let τ : w523151 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * w019135 g k) • Y.action τ (Y.cover.map (w278148 p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := w137186 k₀ dvd z
    obtain ⟨l', hl'⟩ := w137186 k₀ dvd (h.v246168 (hl ▸ z))
    have act := h.action τ (16 * w019135 g k) _ _ (by
      positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, w309993 t hσ hl.symm,
      w309993 t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [w498780 h h']
    exact w735740 v' dvd t' t h' w502181

end w595962

end
