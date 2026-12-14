import P.M89825

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w328453
open Matrix MvPolynomial Function Filter Topology
open w810138.F (w340002 w071643)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}

lemma v709014 {q : K} (h : AlgebraicIndependent ℚ w) (d : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) :
    ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q w) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q w) (pderiv none Q) ≠ 0 := by
  have e : ∀ i : (Finset.univ.erase none : Finset (Option (Fin s))), ∃ a, i.1 = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase i.2)
  choose g hg using e
  obtain ⟨G, -, b⟩ := w228282.K.w523024 (k := ℚ) (x := fun o : Option (Fin s) => o.elim q w) (I := Finset.univ.erase none) (j := none)
    (by convert h.comp g fun a b c => Subtype.ext (by rw [hg, hg, c]) using 2 with i; rw [hg]; rfl) (by simp)
    fun c => d (c.comp (fun o => ⟨o, by simp⟩) fun a b c => congrArg Subtype.val c)
  exact ⟨G, b⟩
lemma w945939 {σ : Type} {a : σ → K} {z : K} (h : IsIntegral (Algebra.adjoin ℚ (Set.range a)) z) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), Q.Monic ∧ Q.eval₂ (aeval a : _ →ₐ[ℚ] K) z = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, rfl, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ((aeval a).rangeRestrict : _ →ₐ[ℚ] _).toRingHom)
    (Polynomial.map_surjective _ (aeval a).rangeRestrict_surjective P) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨Q, m', e⟩
variable (δ L₀ n) in
structure v364617 (R : Set K) (x x₁ : Fin s → K) : Prop where
  sg : ∀ q ∈ w046264 δ L₀ n, q ∉ R → q⁻¹ ∈ R
  m : ∀ a, x a ∈ w046264 δ L₀ n ∧ x₁ a ∈ L₀ ∧ x₁ a ∈ R
  w382937 : ∀ x' : Fin s → K, (∀ a, x' a ∈ w046264 δ L₀ n ∧ x' a ∈ R) → w218667 δ x' / w218667 δ x ∈ R
lemma w809121 (j : K →+* ℂ) {y : L → ℂ} (h : y ∈ w249891 fun a : L => j a) : w300491 y := fun P e =>
  w621369 h P ((w228282.w642562.w468006 j.toRatAlgHom _ P).trans (by rw [e, map_zero]))
lemma w485992 (j : K →+* ℂ) {a : K} (m : a ∈ w682062 L) : ev (fun a : L => j a) a = j a :=
  (w228282.w642562.w468006 j.toRatAlgHom _ _).trans (congrArg j (w227232 m))
lemma w201548 (y : L → ℂ) (a : K) : eval y (MvPolynomial.map (algebraMap ℚ ℂ) (w455305 L a)) = ev y a := eval_map _ _ _

variable [Fintype L] {κ ι : Type} [Fintype κ] [Fintype ι] (j : K →+* ℂ) (π : κ → L) {I : Fin s → κ} {J : ι → κ}
lemma w873203 (sec : w283504) (S : v568754 δ L₀ fun a => π (I a)) {m i e k : ℕ} (hL : w046264 δ L₀ (k * i + 1) ⊆ L) (p0 : ∀ c, (π c).1 ∈ L₀)
    (bas : w328365 (fun a : L => j a) (π ∘ I)) {h : MvPolynomial κ ℂ} {Ξ : (w779472 s → κ → ℂ) → w779472 s → ℂ} {C : ℝ} {η : κ → ℂ}
    (hη : η = (fun a : L => j a) ∘ π) (h0 : eval η h ≠ 0)
    (H : ∀ β w, w380327 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → v579169 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e)
    (H0 : ∀ β, w380327 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0) :
    ∃ (g : MvPolynomial L ℂ) (f : (L → ℂ) → ℂ), eval (fun a : L => j a) g ≠ 0 ∧
      (∀ b ∉ w071643 w340002 fun a : L => j a, ∃ y ∈ w249891 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0) ∧
      ∀ y ∈ w249891 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ w249891 (fun a : L => j a) → f y' = F y') ∧
        ∃ x, Top δ L₀ (w340883 y) (k * i) x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ w340883 y (x₁ a) ≤ B) →
          ‖f y‖ * w340883 y (π (J c)) ^ k * w340883 y (w218667 δ x₁) ^ (3 ^ i * e) ≤
            |C| ^ k * B ^ (2 * s * (3 ^ i * e)) * w340883 y (w218667 δ x) ^ (m * k + 3 ^ i * e) := by
  subst hη
  obtain ⟨g, w586492, hg⟩ := sec s L _ _ bas
  choose! β w747348 w583709 w462446 using hg
  have w277002 : ∀ y ∈ w249891 fun a : L => j a, eval y g ≠ 0 → β y (y ∘ π ∘ I) = y := fun y a b => ((w583709 y a b).self_of_nhds a).symm
  have sp : ∀ q : L, ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) (pderiv none Q) ≠ 0 := fun q =>
    v709014 (bas.1.of_comp j.toRatAlgHom) fun c => (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (bas.2 q)
  choose Q w087246 w105579 using sp
  have w358612 := fun q : L => w787867 (L := L) (u := fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (Option.rec (w672670 q.2) fun a => w672670 (π (I a)).2) (pderiv none (Q q))
  have w151872 : ∀ y : L → ℂ, AnalyticAt ℂ (fun y : L → ℂ => y ∘ π ∘ I) y := fun y =>
    analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id _
  have ce : ∀ (P : MvPolynomial L ℂ) y, eval y P ≠ 0 → ∀ᶠ y' in 𝓝 y, eval y' P ≠ 0 := fun P y =>
    (continuous_eval P).continuousAt.eventually_ne
  have loc : ∀ y ∈ w249891 fun a : L => j a, eval y g ≠ 0 → eval y (rename π h) ≠ 0 → ∀ᶠ y' in 𝓝 y, y' ∈ w249891 (fun a : L => j a) →
      Ξ (fun z => β y' z ∘ π) (y' ∘ π ∘ I) = Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) := fun y a b c => by
    filter_upwards [ce _ y b, ce _ y c, w583709 y a b, (w151872 y).continuousAt.eventually (w747348 y a b).ev] with y' b' c' d1 d2 a'
    rw [eval_rename] at c'
    exact (H _ _ (d2.comp π) (by rwa [← d1 a'])).1 _ ((d2.v584265 (by rw [← d1 a']; exact w583709 y' a' b')).fun_comp (· ∘ π))
  refine ⟨g * rename π h * ∏ q, MvPolynomial.map (algebraMap ℚ ℂ) (w455305 L (aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (pderiv none (Q q)))), fun y => Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I) ^ k, ?_, fun b hb => ?_, fun y hy g1 => ?_⟩
  · simp only [map_mul, map_prod, w201548, eval_rename, w485992 j (w358612 _)]
    exact mul_ne_zero (mul_ne_zero w586492 h0) (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero j).2 (w105579 q))
  · have s1 := w747348 _ w748587 w586492
    have e0 := w277002 _ w748587 w586492
    have t := s1.1.continuousAt.tendsto
    rw [e0] at t
    obtain ⟨z, w617143, w020316, w209388, w574720⟩ := ((not_eventually.1 fun c => hb (w462446 _ w748587 w586492 b c)).and_eventually (s1.2.and
      ((t.eventually (loc _ w748587 w586492 (by rwa [eval_rename]))).and ((H _ _ (s1.comp π) (by rwa [e0])).2.1.continuousAt.eventually_ne
        (H0 _ (s1.comp π) (congrArg (· ∘ π) e0)))))).exists
    refine ⟨_, w020316.1, w617143, pow_ne_zero _ ?_⟩
    rwa [w209388 w020316.1, w020316.2]
  simp only [map_mul, map_prod, w201548, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at g1
  obtain ⟨⟨g1, g2⟩, w731638⟩ := g1
  have s1 := w747348 y hy g1
  have e0 := w277002 y hy g1
  obtain ⟨-, w464246, w236842⟩ := H _ _ (s1.comp π) (by rwa [e0, ← eval_rename])
  refine ⟨⟨fun y' => Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) ^ k, (w464246.comp_of_eq (w151872 y) rfl).pow k,
    (loc y hy g1 g2).mono fun y' a b => congrArg (· ^ k) (a b)⟩, ?_⟩
  have G : w161820 δ L₀ (β y) (y ∘ π ∘ I) (k * i) := by
    have w969539 : ∀ a, ev y a ≠ 0 → ∀ᶠ z in 𝓝 (y ∘ π ∘ I), ev (β y z) a ≠ 0 := fun a n =>
      (w354640 s1.1 a).continuousAt.eventually_ne (show ev (β y (y ∘ π ∘ I)) a ≠ 0 by rw [e0]; exact n)
    filter_upwards [s1.ev, eventually_all.2 fun q => w969539 _ (w731638 q (Finset.mem_univ q))] with z a b
    exact ⟨a.1, w809121 j a.2.self_of_nhds.1, fun q hq => S.w107538 hL a.1 (a.2.mono fun z c => ⟨w809121 j c.1, fun a =>
      ((w809121 j c.1).val (π (I a))).trans (congrFun c.2 a)⟩) hq (w087246 ⟨q, hL (.inl hq)⟩) (b ⟨q, hL (.inl hq)⟩)⟩
  have V := (w809121 j hy).w161593 (NormedField.toAbsoluteValue ℂ)
  obtain ⟨x, t⟩ := S.top V fun a c => w672670 (hL c)
  obtain ⟨x₀, t₀⟩ := S.top V (n := 0) fun a c => w672670 (hL (mono (by omega) c))
  refine ⟨x, t, fun c x₁ B w971503 hB => ?_⟩
  have b := S.bound hL G (T := ‖Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I)‖ * w340883 y (π (J c))) (m := m) (i := i) (e := e)
    (mul_nonneg (norm_nonneg _) (V.nn _)) (abs_nonneg C) (fun A x a x1 w555825 => by
      have := w236842 A x a x1 (fun c c1 => (w555825 _ (p0 c) ((congrArg norm (G.self_of_nhds.2.1.val (π c))).trans_le c1)).congr
        (G.mono fun z d => d.2.1.val _)) c
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, e0, Function.comp_apply, ← (w809121 j hy).val] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (x₀ := x₀) (x' := x) (by rw [e0]; exact t₀)
    (by rw [e0]; exact t) k le_rfl x (by rw [e0]; exact t)
  rw [e0] at b
  have d := pow_le_pow_left₀ (V.nn _) ((t₀.2 x₁ fun a => (hB a).1).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (g := fun _ => B ^ 2) (fun a _ => by positivity) fun a _ => pow_le_pow_left₀ (by positivity) (max_le w971503 (hB a).2) 2) (V.nn _))) (3 ^ i * e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at d
  rw [norm_pow, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg (mul_nonneg (norm_nonneg _) (V.nn _)) k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

lemma w642268 (p1 : w810138.F.w047994) (w425014 : w521597) (ib : w063370) (w398810 : w164138) (S : v568754 δ L₀ w) (hL : w046264 δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (w586492 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ w071643 w340002 fun a : L => j a, ∃ y ∈ w249891 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ w249891 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ w249891 (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (w340883 y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ w340883 y (x₁ a) ≤ B) →
        ‖f y‖ * w340883 y (u c) ^ k * w340883 y (w218667 δ x₁) ^ e ≤ C * B ^ e' * w340883 y (w218667 δ x) ^ a) :
    ∃ (z : K) (r : ℕ), z ≠ 0 ∧ 0 < r ∧ ∀ (R : Set L) (x x₁ : Fin s → L) c, v364617 δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) →
      ∃ Q : Polynomial (MvPolynomial R ℚ), Q.Monic ∧ Q.eval₂ (aeval fun r : R => r.1.1 : _ →ₐ[ℚ] K)
        (z * (u c ^ k * w218667 δ (x₁ ·) ^ e * (w218667 δ (x ·))⁻¹ ^ a) ^ r) = 0 := by
  classical
  have pr := (p1 L w340002 fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ w046264 δ L₀ (n + 1), q ∈ w682062 L := fun q c => w672670 (hL c)
  have le : ∀ y ∈ w249891 fun a : L => j a, ∀ q ∈ L, w340883 y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((w809121 j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A, b, w277002, hb⟩ := w425014 L _ g f (e' + a) C pr (w642866 w748587 w586492) fun y hy g1 => ⟨by
    obtain ⟨x, t, w236842⟩ := (H y hy g1).2
    have V := (w809121 j hy).w161593 (NormedField.toAbsoluteValue ℂ)
    have := w236842 c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.v122109, show w340883 y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.w588131 fun a => (t.1 a).1))) a)
      (by positivity)), (H y hy g1).1⟩
  let τ := {t : Set L × (Fin s → L) × (Fin s → L) × ι // v364617 δ L₀ n (Subtype.val '' t.1) (t.2.1 ·) (t.2.2.1 ·)}
  let G : τ → K := fun t => u t.1.2.2.2 ^ k * w218667 δ (t.1.2.2.1 ·) ^ e * (w218667 δ (t.1.2.1 ·))⁻¹ ^ a
  have m1 := fun t : τ => r1 _ (S.w588131 fun a => mono n.zero_le (t.2.m a).2.1)
  have w066881 := fun t : τ => S.w588131 fun a => (t.2.m a).1
  have w894543 := fun t : τ => r1 _ (S.inv' _ _ (w066881 t))
  have w258653 := fun t : τ => mul_mem (pow_mem (w672670 (u t.1.2.2.2).2) k) (pow_mem (m1 t) e)
  obtain ⟨z, w617143, z0, r, w575353, hz⟩ := w398810 L τ (fun a => j a) A b (fun t => w455305 L (G t)) (fun t => t.1.1) (by
    obtain ⟨y, hy, w747348, f1⟩ := nz b w277002
    exact w642866 hy fun c => f1 (by rw [(hb y hy w747348).2, c, zero_div])) w277002 fun t => by
      obtain ⟨Q, w087246, w105579⟩ := ib L _ (A * MvPolynomial.map (algebraMap ℚ ℂ) (w455305 L (G t))) b t.1.1 pr w277002 fun B =>
        ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy w747348 hB => by
          obtain ⟨x, w370229, w236842⟩ := (H y hy (hb y hy w747348).1).2
          have V := (w809121 j hy).w161593 (NormedField.toAbsoluteValue ℂ)
          have hB' : ∀ q ∈ Subtype.val '' t.1.1, w340883 y q ≤ max 1 B := by
            rintro _ ⟨q, hq, rfl⟩
            exact (congrArg norm ((w809121 j hy).val q)).trans_le ((hB q hq).trans (le_max_right _ _))
          obtain ⟨f1, f2⟩ := S.w178583 V r1 (fun a => x a ∉ Subtype.val '' t.1.1) fun a => (w370229.1 a).1
          have w207706 := hB' _ (t.2.w382937 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, t.2.sg _ (w370229.1 a).1 c]⟩)
          rw [div_eq_mul_inv, show w340883 y _ = _ from V.mul _ (r1 _ (S.w588131 f1)) _ (w894543 t)] at w207706
          have w816711 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
            (fun a _ => by split_ifs <;> positivity) fun a _ => by
              split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (w370229.1 a).2]))) (V.nn _)).trans w207706
          rw [map_mul, w201548, mul_div_right_comm, ← (hb y hy w747348).2, norm_mul, show ‖ev y (G t)‖ = _ from
            V.mul _ (w258653 t) _ (pow_mem (w894543 t) a), V.mul _ (pow_mem (w672670 (u _).2) k) _ (pow_mem (m1 t) e), V.pow (w672670 (u _).2),
            V.pow (m1 t), V.pow (w894543 t), ← mul_assoc, ← mul_assoc]
          refine (mul_le_mul_of_nonneg_right (w236842 _ _ _ (le_max_left 1 B) fun a => ⟨(t.2.m a).2.1, hB' _ (t.2.m a).2.2⟩)
            (pow_nonneg (V.nn _) a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (V.nn _)) w816711 a) (by positivity)⟩
      exact ⟨Q, w087246, fun y hy w747348 => by have := w105579 y hy w747348; rwa [map_mul, w201548] at this⟩
  obtain ⟨z, rfl⟩ : z ∈ j.fieldRange := (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)) w617143
  refine ⟨z, r, fun c => z0 (by rw [c, map_zero]), w575353, fun R x x₁ c o => ?_⟩
  have := hz ⟨(R, x, x₁, c), o⟩
  rw [Set.image_eq_range] at this
  obtain ⟨Q, w087246, w105579⟩ := w945939 this
  refine ⟨Q, w087246, j.injective ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, map_mul, map_pow, ← w105579]
  congr 1
  exacts [RingHom.ext fun P => (w228282.w642562.w468006 j.toRatAlgHom _ P).symm,
    congrArg (j z * · ^ r) (w485992 j (mul_mem (w258653 ⟨(R, x, x₁, c), o⟩) (pow_mem (w894543 ⟨(R, x, x₁, c), o⟩) a))).symm]

end w581521.Z.w328453
