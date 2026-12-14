import P.M24072
import P.M29571
set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open w810138 w810138.w250134 Filter Topology MvPolynomial
open w299695 (w524132 w731930 Le)
open w056784.H (v337716)
variable {ι σ : Type}

theorem v121985 [Fintype σ] (Q : Set (ℂ → ℂ)) (h : ∀ φ ∈ Q, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ ∃ a ψ : σ → ℂ → ℂ,
    (∀ s, AnalyticAt ℂ (a s) 0 ∧ ψ s ∈ Q) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), deriv φ t = ∑ s, a s t * ψ s t) :
    ∀ φ ∈ Q, ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := by
  have key : ∀ n : ℕ, ∀ φ ∈ Q, (n : ℕ∞) ≤ analyticOrderAt φ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro φ hφ
      obtain ⟨h1, h2, a, ψ, h3, h4⟩ := h φ hφ
      have a1 := h1.analyticOrderAt_deriv_add_one
      simp only [h2, sub_zero] at a1
      rw [← a1, Nat.cast_succ]
      gcongr
      choose G g1 g2 using fun s => (natCast_le_analyticOrderAt (h _ (h3 s).2).1).1 (ih _ (h3 s).2)
      refine (natCast_le_analyticOrderAt h1.deriv).2 ⟨fun t => ∑ s, a s t * G s t,
        Finset.analyticAt_fun_sum _ fun s _ => (h3 s).1.mul (g1 s), ?_⟩
      filter_upwards [h4, eventually_all.2 g2] with t t1 t2
      simp only [t1, t2, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact fun φ hφ => analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n φ hφ)

theorem w250659 [Fintype ι] {y : ℂ → ι → ℂ} {w : ι → ℂ} {t : ℂ} (h : HasDerivAt y w t) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (w269440 (y t) w f) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, w396567]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add, w493598]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, w837436, aeval_X, w724294]
    exact (hp.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv (by ring)
theorem w354640 [Fintype ι] {y : ℂ → ι → ℂ} (h : AnalyticAt ℂ y 0) (f : MvPolynomial ι ℤ) :
    AnalyticAt ℂ (fun s => aeval (y s) f) 0 := Complex.analyticAt_iff_eventually_differentiableAt.2
  ((Complex.analyticAt_iff_eventually_differentiableAt.1 h).mono fun _ a => (w250659 a.hasDerivAt f).differentiableAt)
theorem w898987 {F : Type} [Field F] {X X' Z : ℕ} {z : ι → F} {I : σ → ι} {P} (h : w151962 X Z z I P) (l : X ≤ X') : w151962 X' Z z I P :=
  ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
theorem w027361 {X : ℕ} (h : w524132 X) : X + X * X ≤ w731930 4 X := ((Le.v570375 le_rfl).add ((Le.v570375 (j := 2) le_rfl).mul (Le.v570375 le_rfl))) h
theorem w548227 [Fintype ι] {k : w228282.w642562.w870640} (z : ι → k) (f : MvPolynomial ι ℤ) : aeval (v337716 z) f = ((aeval z f : k) : ℂ) :=
  (w632286 (v := z) (algebraMap k ℂ) f).1.symm

theorem w461426 (w042049 : w645496) (gen : w802107) : w641060 := by
  intro ι _ k X Y z 𝒟 c st sz tan y w253539 hy f hf w085608
  have w037897 : X ≤ Y := (w299695.w765902 4 X).trans st.le
  have w397505 := st.w641148.mono w037897
  obtain ⟨ρ, n, J, I, P, -, ch, -⟩ := w961102 (γ := Empty) st.w006465 (le_trans (by norm_num) st.w641148)
    (w037897.trans (w299695.w765902 40 Y)) Empty.elim
  obtain ⟨q, w087246, w105579, w358612, -⟩ := gen _ _ k (w731930 5 Y) _ z _ P (w898987 ch ((w027361 st.w641148).trans (st.le.trans (w299695.w765902 5 Y))))
    (w397505.w731930 5) (st.card.trans (w037897.trans (w299695.w765902 5 Y))) (by rw [w299695.w506559]; exact w299695.w249048 (by norm_num) Y)
  replace w358612 := w358612 𝒟 fun j => w105579 _ (fun t r r1 r2 => ?_) (by
    rw [w633594]; exact tan _ (w100780 ((ch.sz j).mono (w027361 st.w641148)) _) (by rw [aeval_rename, ch.root]))
  · have w680947 : AnalyticAt ℂ y 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (hy.mono fun _ a => a.differentiableAt)
    refine v121985 (σ := Unit) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, w105579 f (hf.mono (w299695.w765902 5 Y)) w085608, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨w354640 w680947 f, by simp only [w253539, w548227, w087246 f hf, ZeroMemClass.coe_zero], fun _ _ => c, _,
      fun _ => ⟨analyticAt_const, _, w358612 f hf, rfl⟩, hy.mono fun t ht => ?_⟩
    rw [(w250659 ht f).deriv, Fintype.sum_unique]
    simp only [w633594]
    simp only [w269440, Finset.mul_sum, mul_assoc]
  rw [w559966, map_sum]
  refine (norm_sum_le_of_le _ fun l _ => w418758.mul (sz l) ((w042049 _ _ _ _ l).1
    (w100780 ((ch.sz j).mono ((w027361 st.w641148).trans st.le)) _)) t r r1 r2).trans ?_
  have a : ∀ j, Le j Y Y := fun _ => Le.v570375 le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ one_le_two (((a 4).add ((a 3).add ((a 2).add (a 2)))) w397505)))
    (pow_le_pow_right₀ r1 (((a 4).add (a 4)) w397505)) (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
  rw [pow_add, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (st.card.trans w037897).trans Nat.lt_two_pow_self.le)
    (by clear * -; positivity)

theorem w844567 [Fintype σ] (c0 : w468798.v458626) (P : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ) (h0 : aeval x P = 0)
    (h1 : aeval x (pderiv none P) ≠ 0) : ∃ η : (σ → ℂ) → ℂ, AnalyticAt ℂ η (x ∘ some) ∧ η (x ∘ some) = x none ∧
      (∀ᶠ w in 𝓝 (x ∘ some), aeval (fun o : Option σ => o.elim (η w) w) P = 0) ∧
      ∀ᶠ p in 𝓝 (x ∘ some, x none), aeval (fun o : Option σ => o.elim p.2 p.1) P = 0 → p.2 = η p.1 := by
  have e : ∀ (f : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ),
      w468798.w634623 ((U f).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) = aeval x f := fun f x => by
    rw [w698297, w468798.w634623, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w576856]
  obtain ⟨η, a1, a2, a3, w560602⟩ := c0 σ ((U P).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) (by rwa [e])
    (by rwa [Polynomial.derivative_map, ← w236568, e])
  exact ⟨η, a1, a2, a3.mono fun w h => (e P _).symm.trans h, w560602.mono fun p h h' => h ((e P _).trans h')⟩

theorem w855573 (c0 : w468798.v458626) (gen : w802107) : w606822 := by
  intro γ ν _ _ k X Y κ x st v w573381
  have w037897 : X ≤ Y := (w299695.w765902 4 X).trans st.le
  have w419095 := (w027361 st.w641148).trans st.le
  obtain ⟨ρ, n, J, I₀, P, Q, ch, w729349⟩ := w961102 st.w006465 (le_trans (by norm_num) st.w641148) (w037897.trans (w299695.w765902 40 Y))
    (Sum.inl : γ → γ ⊕ ν)
  obtain ⟨q, w087246, w105579, -, w862949⟩ := gen _ _ k Y _ _ _ P (w898987 ch w419095) (st.w641148.mono w037897) (st.card.trans w037897)
    (w299695.w249048 (by norm_num) Y)
  rw [w920107] at w573381
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim κ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (0 : γ → k) v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Sum.elim J (Sum.inl ∘ I₀) := ⟨_, rfl⟩
  rw [← hz] at ch w729349 w087246 w105579 w573381
  rw [← hw] at w573381
  rw [← hI] at ch w862949
  have w385314 : ∀ {a : k}, a ≠ 0 → (a : ℂ) ≠ 0 := fun h e => h (ZeroMemClass.coe_eq_zero.1 e)
  choose η e1 e2 w694113 _ using fun j => w844567 c0 (P j) (v337716 (z ∘ w802353 I j)) (by rw [w548227, ch.root, ZeroMemClass.coe_zero])
    (by rw [w548227]; exact w385314 (ch.sep j))
  let l : ℂ → Fin ρ ⊕ Fin n → ℂ := fun t s => z (I s) + t * w (I s)
  have w702372 : l 0 = fun s => (z (I s) : ℂ) := funext fun s => by simp [l]
  have la : AnalyticAt ℂ l 0 := analyticAt_pi_iff.2 fun s => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have lt : Tendsto l (𝓝 0) (𝓝 fun s => (z (I s) : ℂ)) := w702372 ▸ la.continuousAt.tendsto
  obtain ⟨y, hy⟩ : ∃ y : ℂ → γ ⊕ ν → ℂ, ∀ t j, y t j = η j (l t) := ⟨_, fun _ _ => rfl⟩
  have w680947 : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun j => by
    simp only [hy]; exact (e1 j).comp_of_eq la w702372
  have w253539 : y 0 = v337716 z := funext fun j => by rw [hy, w702372]; exact e2 j
  have r1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (fun o : Option (Fin ρ ⊕ Fin n) => o.elim (y t j) (l t)) (P j) = 0 :=
    eventually_all.2 fun j => by
      simp only [hy]; exact lt.eventually (w694113 j)
  have r2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, y t (I s) = l t s := r1.mono fun t h s => by
    simpa [ch.free, sub_eq_zero] using h (I s)
  have w080042 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (y t) (rename (w802353 I j) (P j)) = 0 := (r1.and r2).mono fun t h j => by
    rw [aeval_rename, ← h.1 j]
    congr 2
    funext o
    cases o
    exacts [rfl, h.2 _]
  have pa : ∀ j, AnalyticAt ℂ (fun t => aeval (y t ∘ w802353 I j) (pderiv none (P j))) 0 := fun j => by
    simpa only [aeval_rename] using w354640 w680947 (rename (w802353 I j) (pderiv none (P j)))
  have p0 : ∀ j, aeval (y 0 ∘ w802353 I j) (pderiv none (P j)) ≠ 0 := fun j => by
    rw [w253539]; exact (w548227 (z ∘ w802353 I j) _).trans_ne (w385314 (ch.sep j))
  have w773159 := eventually_all.2 fun j => (pa j).continuousAt.eventually_ne (p0 j)
  have w333840 : ∀ (a u : γ ⊕ ν → ℂ) j, aeval (a ∘ w802353 I j) (pderiv none (P j)) ≠ 0 → w269440 a u (rename (w802353 I j) (P j)) = 0 →
      u j = ∑ s, u (I s) * v054026 a I P s j := fun a u j h1 h2 => by
    rw [w195039] at h2
    simp only [v054026, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
    exact eq_div_of_mul_eq h1 (eq_neg_of_add_eq_zero_left h2)
  have w126696 : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt y (fun j => ∑ s, w (I s) * v054026 (y t) I P s j) t := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.1 w680947, r2.eventually_nhds, w080042.eventually_nhds, w773159]
      with t t1 t2 w823203 w748634
    obtain ⟨u, hu⟩ : ∃ u, HasDerivAt y u t := ⟨_, t1.hasDerivAt⟩
    have a1 : ∀ s, u (I s) = w (I s) := fun s => by
      have a2 : HasDerivAt (fun t => l t s) (w (I s)) t := (hasDerivAt_mul_const (w (I s) : ℂ)).const_add (z (I s) : ℂ)
      have a3 : (fun t => y t (I s)) =ᶠ[𝓝 t] fun t => l t s := t2.mono fun _ h => h s
      exact (hasDerivAt_pi.1 hu (I s)).unique (a2.congr_of_eventuallyEq a3)
    refine hu.congr_deriv (funext fun j => ?_)
    have w560602 : (fun t => aeval (y t) (rename (w802353 I j) (P j))) =ᶠ[𝓝 t] fun _ => 0 := w823203.mono fun _ h => h j
    simpa only [a1] using w333840 _ u j (w748634 j) ((w250659 hu _).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq w560602))
  have w884570 : ∀ f, w943200 Y f → aeval z f = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), aeval (y t) f = 0 := fun f s w085608 => by
    refine v121985 (σ := Fin ρ ⊕ Fin n) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, w105579 f s w085608, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    choose f' g1 g2 using fun s => w862949 s f hf
    refine ⟨w354640 w680947 f, by simp only [w253539, w548227, w087246 f hf, ZeroMemClass.coe_zero],
      fun s t => w (I s) * (∏ j, aeval (y t ∘ w802353 I j) (pderiv none (P j)))⁻¹, _, fun s => ⟨analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun j _ => pa j).inv (Finset.prod_ne_zero_iff.2 fun j _ => p0 j)), _, g1 s, rfl⟩,
      (w126696.and w773159).mono fun t ht => ?_⟩
    simp only [(w250659 ht.1 f).deriv, fun s => g2 s ℂ (y t) ht.2, mul_assoc,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun j _ => ht.2 j)]
    simp only [w269440, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have w597132 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ c, y t (.inl c) = κ c := eventually_all.2 fun c => by
    obtain ⟨θ, -, a2, -, w560602⟩ := w844567 c0 (Q c) (v337716 ((z ∘ Sum.inl) ∘ w802353 I₀ c))
      (by rw [w548227, w729349.root, ZeroMemClass.coe_zero]) (by rw [w548227]; exact w385314 (w729349.sep c))
    have w531508 : Tendsto (fun t => y t (.inl c)) (𝓝 0) (𝓝 (y 0 (.inl c))) :=
      (analyticAt_pi_iff.1 w680947 (.inl c)).continuousAt.tendsto
    rw [w253539] at w531508
    filter_upwards [(tendsto_const_nhds.prodMk_nhds w531508).eventually w560602, r2, w884570 (rename (Sum.inl ∘ w802353 I₀ c) (Q c))
      (w100780 ((w729349.sz c).mono w419095) _) (by rw [aeval_rename]; exact w729349.root c)] with t t1 t2 w823203
    refine (t1 ?_).trans (a2.trans (by rw [hz]; rfl))
    rw [← w823203, aeval_rename]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some s =>
      have := t2 (.inr s)
      simp only [l, hI, hw, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, Pi.zero_apply, ZeroMemClass.coe_zero,
        mul_zero, add_zero] at this
      exact this.symm
  refine ⟨fun t i => y t (.inr i), analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 w680947 _,
    funext fun i => by simp only [w253539, hz]; rfl, hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 w126696.self_of_nhds _).congr_deriv ?_,
    fun f s w085608 => ?_⟩
  · refine (w333840 (y 0) (v337716 w) _ (p0 _) ?_).symm.trans (by rw [hw]; rfl)
    rw [w253539]
    refine (w632286 (algebraMap k ℂ) _).2.symm.trans ?_
    rw [w573381 _ (w100780 ((ch.sz _).mono (w027361 st.w641148)) _) (by rw [aeval_rename, ch.root]), map_zero]
  · rw [show Sum.elim (v337716 κ) (v337716 x) = v337716 z from funext (by rw [hz]; rintro (_ | _) <;> rfl), w548227] at w085608
    filter_upwards [w884570 f s (ZeroMemClass.coe_eq_zero.1 w085608), w597132] with t t1 t2
    rw [← t1]
    congr 2
    funext j
    rcases j with c | i
    exacts [(t2 c).symm, rfl]

end w056784.w023567
