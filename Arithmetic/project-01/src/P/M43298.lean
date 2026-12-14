module
public import P.M40612
public import P.M13085
public import P.M06849

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w946554
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

theorem w441119 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero L)
  exact_mod_cast this

theorem v159485 {G G' : ℕ → ℕ} (hL : Lift G G') {s s' : ℕ} (hs : s ≤ s') :
    10 * (s + 1) ^ 3 * (G (G s' + 8 * (s' + 1) ^ 3) + 1) ≤ G' s' := by
  have h := hL.1
  have h1 : s' + 1 ≤ G^[2] s' := h.up (i := 1) (by simpa using h.v269580 s') (by norm_num)
  have h2 : 1000 ≤ G^[2] s' := h.w397981 s'
  have h3 : (s' + 1) ^ 3 ≤ G^[3] s' := h.v049081 h1 (by omega)
  have h4 : 8 * (s' + 1) ^ 3 ≤ G^[4] s' := h.v904578 (h.up h2 (by norm_num) |>.trans' (by norm_num)) h3
  have h5 : G s' ≤ G^[4] s' := h.up (i := 1) (by simp) (by norm_num)
  have w911673 : G s' + 8 * (s' + 1) ^ 3 ≤ G^[5] s' := h.v707039 h5 h4
  have h7 : G (G s' + 8 * (s' + 1) ^ 3) ≤ G^[6] s' := h.v073861 w911673
  have w376869 : G (G s' + 8 * (s' + 1) ^ 3) + 1 ≤ G^[7] s' :=
    h.v707039 h7 (h.up h2 (by norm_num) |>.trans' (by norm_num))
  have w004267 : (s + 1) ^ 3 ≤ G^[6] s' :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (h.up h3 (by norm_num))
  have w754179 : 10 * (s + 1) ^ 3 ≤ G^[7] s' := h.v904578 (h.up h2 (by norm_num) |>.trans' (by norm_num)) w004267
  have w206190 := h.v904578 w754179 w376869
  exact hL.le w206190 (by norm_num)

theorem w708520 (hA : w001329) (hR : w611995) (hB : w642515) (hC : w500454) :
    w946554 := by
  classical
  intro G G' hL hT w982678 w733795 w633919 hGE s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hS w080602 w872332 w097116 w864562 s' hs' T ρ
    hleft hρ w553300
  have w483540 := hL.1
  have hcard : card (𝒞.θ ⊕ 𝒞.η) ≤ s' := by have := hS.w849280; omega
  have hx1 : x (.inl a₀) = 1 := by rw [w864562.base, w864562.one, map_one]
  have hxy : x ∘ Sum.inl = algebraMap L L' ∘ y := funext w864562.base
  have w391614 : G s' ≤ G' s' := hL.le (i := 1) (by simp) (by norm_num)
  rcases hGE s' (𝒞.θ ⊕ 𝒞.η) L' T ρ x (.inl a₀) hcard hρ w553300 hx1 with hex | ⟨K, _, _, w, hind, w107538, v, w319278⟩
  · exact .inl (w211533 w391614 hex)
  set E : w198150 := w198150.mk K T _ hind
  let T' : E.τ → 𝒞.θ := fun t => (t.1).getLeft (hleft _ t.2)
  have hT' : Sum.inl ∘ T' = Subtype.val := funext fun t => Sum.inl_getLeft _ _
  have w492721 : w597018 (G s') E w (.inl a₀) (.inl ∘ T') w107538 x v := by rw [hT']; exact w319278
  have w254762 : x ∘ Sum.inl ∘ T' = fun t : T => x t := by
    rw [← Function.comp_assoc, Function.comp_assoc x, hT']; rfl
  have he1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hxe : logHeight (x ∘ Sum.inl) = finrank L L' * logHeight y := by
    rw [hxy]; exact w439130.w056416.w469177 y
  have hdisc := w441119 L
  have hsG : s ≤ G s' := hs'.trans (w483540.v269580 s').le
  rcases isEmpty_or_nonempty T with hE | w713276
  ·
    right
    have w217862 : w440010 w x := by
      have := w260890 Sum.inl w319278.w312409
      exact this
    have hh := hB G w483540 hT (G s') E (𝒞.θ ⊕ 𝒞.η) L' w x hE w319278.w002935 w217862
    have hy : logHeight y ≤ logHeight x := by
      have h1 : logHeight y ≤ logHeight (x ∘ Sum.inl) := by
        rw [hxe]; nlinarith [logHeight_nonneg y]
      exact h1.trans (logHeight_comp_le _ _)
    have hd : (finrank ℚ L' : ℝ) ≤ s := by exact_mod_cast w864562.degree
    have hN : 2 * (G^[9] (G s') * s) ≤ G' s' := by
      have a1 : G^[9] (G s') ≤ G^[10] s' := by rw [← Function.iterate_succ_apply]
      have a2 : s ≤ G^[10] s' := hsG.trans (w483540.up (i := 1) (by simp) (by norm_num))
      have a3 := w483540.v904578 a1 a2
      have w560602 : 2 ≤ G^[11] s' := (w483540.up (w483540.w397981 s') (by norm_num)).trans' (by norm_num)
      exact hL.le (w483540.v904578 w560602 a3) (by norm_num)
    have hN' : (2 * (G^[9] (G s') * s) : ℝ) ≤ G' s' := by exact_mod_cast hN
    have hpos : 0 ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    have w756733 : (0 : ℝ) ≤ G^[9] (G s') := Nat.cast_nonneg _
    unfold w098372
    nlinarith
  ·
    obtain ⟨f₀, hf₀⟩ := w864562.ne_zero.2
    have w868588 : ∀ {e : ℕ}, e ≤ G' s' → w536890 e (x ∘ Sum.inl ∘ T') →
        w536890 (G' s') (fun t : T => x t) := fun he hx => by
      rw [w254762] at hx; exact w211533 he hx
    have w004267 : G^[9] (G s') ≤ G' s' := by
      rw [← Function.iterate_succ_apply]; exact hL.le (i := 10) le_rfl (by norm_num)
    rcases hA G w483540 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' w107538 x v E₀ f₀ hS hsG w492721 w864562.isOpen
      w864562.ne_zero.1 hf₀ with hex | ⟨w577078, w669210, w293587, htan⟩
    · exact .inl (w868588 w004267 hex)
    rcases hR G w483540 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' w107538 x v hS hsG w492721 with hex | ⟨k, col, hrw, hrx⟩
    · exact .inl (w868588 w004267 hex)
    set w821985 := G s' + 8 * (s' + 1) ^ 3 with hsK
    have w331590 : G s' ≤ w821985 := Nat.le_add_right _ _
    have w371099 : s ≤ w821985 := hsG.trans w331590
    have hGK : G w821985 ≤ G' s' := le_trans (by
      have := v159485 hL hs'
      nlinarith [Nat.one_le_pow 3 (s + 1) (by omega)]) (v159485 hL hs')
    have w795580 : finrank ℚ L' ≤ s := w864562.degree
    have w244574 : finrank ℚ L ≤ finrank ℚ L' := by
      rw [← Module.finrank_mul_finrank ℚ L L']
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    obtain ⟨hk, hP⟩ := w982678 s g (w194281 g n) k 𝒞 𝓗 E.τ L L' y x a₀ E₀ T' v col hS w080602 w864562 htan hrx
    have hK := w733795 w821985 g b k 𝒞 𝓗 E L' w a₀ T' w107538 x v E₀ col (w587752 w371099 hS) w080602 (by omega)
      (w014760 w371099 w097116) (w795580.trans w371099) (w175912 w331590 w492721) w577078 w669210 ⟨f₀, w293587⟩ hrw
    dsimp only at hK
    rcases hK with hex | hK
    · exact .inl (w868588 hGK hex)
    have w967377 : w597018 w821985 E (w ∘ Sum.inl) a₀ T' w107538 (algebraMap L L' ∘ y) (fun t => v t ∘ Sum.inl) := by
      rw [← hxy]; exact w175912 w331590 (w343922 w492721)
    rcases w633919 w821985 𝒞.θ E L L' (w ∘ Sum.inl) a₀ T' w107538 y (fun t => v t ∘ Sum.inl) ((w244574.trans w795580).trans w371099)
      w967377 with hex | w688451
    · left
      have := w598539 (algebraMap L L') hex
      refine w868588 hGK ?_
      rw [show x ∘ Sum.inl ∘ T' = (algebraMap L L' ∘ y) ∘ T' from by rw [← hxy]; rfl]
      exact this
    right
    unfold w274347 at w688451
    rw [← hxy] at w688451
    rw [hxe] at hP hK
    have w564680 := w864562.w643439
    have hfr := w864562.frames
    rw [hxe] at w564680 hfr
    have hc0 : (0 : ℝ) ≤ G w821985 := Nat.cast_nonneg _
    have w663889 : (G s : ℝ) ≤ G w821985 := by exact_mod_cast w483540.1 w371099
    have w579870 : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
    have hP' : 2 * logHeight (w368697 (fun e (q : E.τ × 𝓗.E) => 𝓗.v137121 x a₀ (v q.1) e q.2) col) +
        (k * (card E.τ - 1 : ℝ) - 1 / (w194281 g n + 1 : ℝ)) * (finrank L L' * logHeight y) ≤
        k * logHeight (w290733 (x ∘ Sum.inl) fun t => v t ∘ Sum.inl) + G w821985 * finrank ℚ L' := by
      have := mul_le_mul_of_nonneg_right w663889 w579870
      have hc : ((k * (card E.τ - 1) : ℕ) : ℝ) = k * (card E.τ - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos)]; simp
      linarith
    have hfin := hC s w821985 g n k 𝒞.k₁ (card E.τ) (G w821985) (finrank L L') (finrank ℚ L') (logHeight y)
      (Real.log |(discr L : ℝ)|) (Real.log |(discr L' : ℝ)|) _ _ (logHeight fun E => aeval x (𝓗.D E))
      (logHeight fun f => aeval x (𝒞.W f)) hk (by have := hS.w849280; omega) (by omega)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)) (Nat.le_add_left _ _)) hc0 he1 (by exact_mod_cast w795580) (logHeight_nonneg y) hdisc hP' hK w688451
      (by linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ s from le_rfl) w579870])
      (by linarith) (by have := w864562.discriminant; linarith)
    unfold w098372
    have w471838 : (10 * (s + 1) ^ 3 * (G w821985 + 1) : ℝ) ≤ G' s' := by exact_mod_cast v159485 hL hs'
    linarith

end w439130.w611278.w960669.w946554
