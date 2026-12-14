import P.M33389
import P.M16882

section

open w403962.w864268 w403962.v724242 w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

section
open Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : w982096} {e : w456366 →+* ℂ}
    {C : Type} [AddCommGroup C]
  {j : w340506 (Fin g) →+ C} {σ : RingAut ℂ} {φ : w581640 (e '' K) →* Module.End ℤ C}

private theorem w787080 (h : v935882.w433223 Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (w340506 (Fin g)))
      (u : w340506 (Fin g) → v892385 (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (w202013 H (w635763 Ω a) (w635763 Ω b)).im) ∧
        Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (w202013 H (w635763 Ω a) (w635763 Ω l) + w202013
          H (w635763 Ω l) (w635763 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, v935882.w540858 hσ⟩ (j a) = j a' → ∃ c : ℂ,
        (fun b => σ (w456002 4 Ω a b)) = c • u a') ∧ v935882.w870610 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.w643088
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : w513566 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := w749095 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (w099752 l) = 0 ↔ ‖P.symm (P (w099752 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (w070192 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (w070192 g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (w315317 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g)) :=
    ((φ ⟨σ, v935882.w540858 hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have w544947 {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, v935882.w540858 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : v935882.w195558 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (v935882.w573866 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (v935882.w573866 h hσ a).1.elim fun a' k => ⟨P a', w544947.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [w544947, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [w544947, map_zero, map_zero,
      map_eq_zero_iff _ (v935882.w227233 _)]; rfl,
    fun x => (h.w499379 ⟨σ, v935882.w540858 hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, w589363, w087246, w105579, w358612⟩ := cg.w525098
  let A : LinearMap.BilinForm ℝ (w340506 (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (w202013 H (P a) (P b)).im)
    (fun _ _ _ => by simp [w202013, mulVec_add]) (fun _ _ _ => by
      simp [w202013, mulVec_smul])
    (fun _ _ _ => by simp [w202013]) fun _ _ _ => by simp [w202013]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := w105579 0 0 G.zero_mem
    exact (w153325 h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : v935882.w947869 j A :=
    fun a ha b hb => (w057801.v060145 w589363 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, w589363.w735293, fun a b => hP ▸ rfl, w589363.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ w087246 (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => w105579 _ a (w544947.2 (by rw [P.symm_apply_apply, k])),
      v935882.w264080 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := w358612 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨v935882.w540858 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem w780174 (h : v935882.w433223 Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) {w : w340506 (Fin g) → v892385 (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a,
      w (a + 4 • l) = w244397 (16 * w040172 a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, v935882.w540858 hσ⟩ (j a) = j a' → ∃ c : ℂ,
      (fun b => σ (w456002 4 Ω (4 • a) b)) = c • w (4 • a')) :
    v935882.w870610 j φ (w932293 g) σ := by
  obtain ⟨H, B, u, w735293, hB, hu, q₁, q₂, pair⟩ := w787080 h hσ
  obtain ⟨P, hP⟩ := h.sg.w643088
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, w067903 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (v935882.w573866 h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (w456002 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.w023966 (by decide) four_ne_zero a (funext fun b => by
        simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c,
      mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : w340506 (Fin g)) : ℂ :=
    Real.pi * (w202013 H (w635763 Ω a) (w635763 Ω l) + w202013 H
    (w635763 Ω l) (w635763 Ω l) / 2) -
    Real.pi * Complex.I * (16 * w040172 a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, w040172, w202013, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine w367983 (A := B) (A' :=
    w932293 g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := w676403 (w084060 hu hw ne hc) c₀ (hβ _) (hβ _)
    (mult (hm _ (w315317 i')))
    (mult (hm _ (w315317 i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • w070192 g i = x at key
  generalize 4 • m • w070192 g i' = y at key
  have zero (a : w340506 (Fin g)) :
    w040172 0 a = 0 ∧ w202013 H (w635763 Ω 0) (w635763 Ω a) = 0 :=
    ⟨by simp [w040172], by simp [← hP, w202013]⟩
  simp only [β, zero, w925503 (a := y) (b := x),
    w525152 w735293 (w635763 Ω x) (w635763 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * w040172 x y)
  simp at key
  linarith

end

open Matrix

variable {K : w158202} [NumberField K] {A B : w440208 K} {e : w687479 →+* ℂ}
    {g q k m m' : ℕ} {F : w683817 A e g}
  {F' : w683817 B e g} {Y : w051455 g q m (w511088 A (e.comp (algebraMap K w687479)))
    (w523151 (e '' K))}
  {Y' : w051455 g q m' (w511088 B (e.comp (algebraMap K w687479))) (w523151 (e '' K))}

theorem w683817.w528823.w374067 (h : F.w528823 Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ w635763 Y.cover.Ω a))
      (form : F.w232148 Y.cover.Ω N T E) (hχ : w063272 χ)
    (s : w115993 K) : w403993 (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : w552837.w567798 (w552837.w209709 A) Y.cover.Ω Y.cover.map :=
    ⟨F.dim_eq, Y.cover.w499241,
    ⟨fun a z => w467943.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (w467943.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter,
        F.exp, N',
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, hN', map'⟩
  obtain ⟨φ, ga, w624795, key⟩ := w917216 t
  obtain ⟨σ, hσ⟩ := w475140 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : v892385 (Fin g) 4 =>
    Y.w175774.w739495 (t := w680086 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [w881204, smul_smul, w478646,
      w699023]
    generalize (w881019 b).1 ⬝ᵥ l.2 - (w881019 b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := w780174 ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.w175774.isTheta i).1.v887515.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.w175774.isTheta i).2 l hl) (4 • a), w360844,
        ← mul_assoc (w244397 _), ← w928827,
        smul_add, smul_smul, w941737, w537319,
          w537319, w925503 (a := l),
        w205253 (t := 0) 0 (by push_cast; ring), w922061, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ :=
        Y.conjugate ⟨σ, v935882.w540858 fix⟩ a a'
        (.trans (w511088.ext ((mor _ _).trans (w624795 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [w456002, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum,
        Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine w593503 fun n => (w231453 (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b =>
    Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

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

theorem w838412.v926264.symm {S} (h : c.v926264 c' K q d S) :
    c'.v926264 c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, w050415, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := w050415 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem w950729 (l : w920138 g k) :
    w278148 l = ((16 * w019135 g k : ℕ) : ℝ)⁻¹ • w099752 (w881019 l) := by
  rw [w278148, v422919, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem w068783 {l : w920138 g k} (h : w881019 l = 0) :
    w278148 l = 0 := by
  rw [w950729, h, w677266, smul_zero]

private theorem w699950 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : w920138 g k}
    (h : ∃ t, w881019 l' = 2 • (w881019 l + (8 * k * w019135 g k) • t)) :
    Y.cover.map (w278148 l') = 2 • Y.cover.map (w278148 l) := by
  obtain ⟨t, h⟩ := h
  rw [w165343 k₀ hq (x := 2 • w881019 l) (t := t) (by
    rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    w950729, smul_comm 2, show w099752 (2 • w881019 l) = 2 • w099752
      (w881019 l) from map_nsmul (w089635 g) 2 _]

private theorem w624520 (t : Y.w124139 e c) {σ : w523151 (e '' K)}
    {s : RingAut w687479}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : w920138 g k} (h : c.w891620 s l l') :
    Y.action σ (Y.cover.map (w278148 l)) = Y.cover.map (w278148 l') :=
  w107686.2 ((w737193 (w882237 _)).2 fun i j => by
    simp only [t.w817967, hs, ← map_mul, h i j])

private theorem w992701 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : w920138 g k, (∃ t, w881019 l = q • t) → Y.cover.map (w278148 l) ∈ S) :
      Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : w019135 g k ≠ 0 := by
    unfold w019135 w100696
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : w019135 g k = q * (16 * q * R.factorial * (u * w100696 g (16 * k))) := by
    rw [w019135]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (w884518.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.w175774.isTheta i).v262091) hQ).w553762 Y.cover.w499241
      (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := w158364 (m := 16 * k * w019135 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : w881019 b = q • l + (16 * k * w019135 g k) • (-l') := by
    rw [zero_add b, show w881019 (0 : w920138 g k) = 0 by
      ext <;> simp [w881019], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (w165343 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v w573381 =>
    ⟨l + (16 * v * w019135 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [w573381]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [w817967, show w099752 (q • l) = q • w099752 l from map_nsmul (w089635 g) q l,
    ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, v422919, hM]
  congr 2
  push_cast
  field_simp

theorem w838412.v926264.w465498 {S} (h : c.v926264 c' K q d S) (v : c.v225906 K n)
    (dvd : q * q * (w289046 g q d).factorial ∣ k) (t : Y.w124139 e c) (t' : Y'.w124139 e c') :
    Y.w127666 Y' d ((fun p => (Y.cover.map (w278148 p.1),
      Y'.cover.map (w278148 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, w050415, ⟨w623496, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [w068783, z₁, z₂]⟩, ?_, fun σ => ?_,
    w992701 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (w699950 v.ne_zero hq u)
      (w699950 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := w220579 e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := w050415 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (w624520 t hs u).symm (w624520 t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := w623496 l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => w458396 fun μ => e (G i μ)
  have table (l i) :
    eval (Y.w817967 (w278148 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.w817967, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← w068783 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := w075864.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := w075864.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (w737193 (x := fun i => eval (Y.w817967 (w278148 p.1)) (Q i))
    (Y'.w882237 (w278148 p.2))).2 fun i j => by
      simp only [table, t'.w817967, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.w817967 a = _ from _root_.funext hκ, w119904 (hQ i), hu, hκ']
  ring

end w595962

end
