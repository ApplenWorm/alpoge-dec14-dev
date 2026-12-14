import P.M57609
import P.M60705

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w646443 w478944 w704127 w957165 v834982 w344779 w756867 w935253)
open w357961.w560388.w846893 (v973332 v129527 w722469 w664217 w271546 w240864 w084218 w502878 ev w606670 w516864 w230301)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem w816255 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    w271546 p dep (w646443 p) ω γ ≤ w240864 p dep (w646443 p) ω γ' :=
  fun _ hQ => w516864.2 fun a ha => lt_of_le_of_lt (w606670.1 hQ a ha) h

private theorem w376082 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    w240864 p dep (w646443 p) ω γ ≤ w240864 p dep (w646443 p) ω γ' :=
  fun _ hQ => w516864.2 fun a ha => lt_of_lt_of_le (w516864.1 hQ a ha) h

private theorem w592518 {y : w560388.w846893.w300491 p ι (w646443 p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    w084218 dep (w646443 p) y ω θ ≤ w084218 dep (w646443 p) y ω θ' :=
  fun _ hQ => w230301.2 fun a ha => lt_of_le_of_lt h (w230301.1 hQ a ha)

private theorem w417832 {n : ℕ} (w578199 : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (w646443 p) dep (w664217 p (w646443 p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (w646443 p) dep (w664217 p (w646443 p) z) :=
  w560388.w846893.w480998 fun l =>
    w560388.w846893.w049429 (G.w764462.w350706 (w578199 l) _)

private theorem w344028 [DecidableEq ι] (N N' : ℝ) :
    ∀ x : w689164 (w667447 ι (ι → ℤ)), w451021 p dep N N' x ≤ w240864 p dep (w646443 p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (w344028 N N' x)
  | .inf x y => sup_le (w344028 N N' x) (w344028 N N' y)
end Spaces

section w731238
variable {ι : Type}

private theorem w315453 {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((w213154 w ws T c).map (w300223 e)).map (G.w984794 g) =
      w213154 (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [w213154, w689164.v350108, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (w689164.sup _) ih

private theorem w139220 {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : w689164 (w667447 ι V)}
    (hK : K.v783589 (w667447.v364617 k)) : ((K.map (w300223 e)).map (G.w984794 g)).v783589 v732368 := by
  have h : (K.map (w300223 e)).v783589 fun a => v732368 (G.w984794 g a) :=
    w689164.v783589.v011456 (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact w689164.v783589.v011456 (fun _ ha => ha) h
end w731238

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {X : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)}

private theorem w671823 (d : w704127 ζ κ (w957165 dep) X) (Y : v868193 p W.M (w957165 dep) κ)
    (hY : Y.tow207321 = d.w281695) {s : w816080} {P : w478944} {σ : ℝ} (w713276 : Nonempty (G.w036615 dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : w689164 (w667447 ι V)) :
    G.w634623 s ζ X σ y x =
      (x.map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (w185648 Y.tow207321 P) := by
  unfold G.w634623
  rw [w689164.w979088, w689164.v803917, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.w762771.w707343 d w713276 hA hN hΔ _ T θ
  | c ω γ => exact G.w762771.w229157 d w713276 hA hN hΔ ω γ
end Prime

theorem w081014 : w337679 := by
  intro scale w281695 w582376 cells upper lower unit w119621 bound ι _ _ dep n c E w713276 w578199 hc hE
  obtain ⟨w773225, w354342, w749115, w172889⟩ := bound ι dep n c E (w879222 (c * n))
    (Fintype.card (v973332 dep)) (w885786 c n E) w713276 w578199 hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (v973332 dep) : ℝ) with hb
  set a : ℝ := (w879222 (c * n) : ℝ) with ha
  set F : ℝ := (w885786 c n E : ℝ) with hF
  have w228570 : Nonempty (G.w036615 dep) := ⟨⟨(w713276.some, 0), (w578199 w713276.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (v973332 dep) := Fintype.card_pos_iff.2 w228570
  have w489760 : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (w578199 w713276.some).1.trans_le (w578199 w713276.some).2
  have w370334 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have w908112 : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) w370334
  have w748464 : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : w816080 := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have w924906 : b ≤ b ^ 3 := le_self_pow₀ w489760 (by norm_num)
  have w187632 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, w773225]
  have w238992 : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have w743421 : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have w503267 : 5 * b ≤ F := by
    have w306891 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [w370334]
    have h1 := mul_le_mul w187632 w306891 (by norm_num) hna.le
    have hx := mul_le_mul w924906 h1 (by norm_num) (by positivity)
    linarith only [hx, w172889, w489760]
  have w203289 : 1 ≤ F := by linarith
  have w397722 : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have w639603 :=
      mul_le_mul_of_nonneg_left (mul_le_mul w924906 w238992 (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [w639603, h0, w172889]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [w397722, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul w187632 w489760 zero_le_one hna.le, w908112]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex w405995 hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w001928 : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have w653367 : F ≤ k * F * F := by
    have := mul_le_mul w578897 (le_mul_of_one_le_left (by linarith) w203289 : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have w911751 : 5 ≤ σ := by linarith only [w653367, w001928, w503267, w489760]
  have w732630 : 0 < σ := by linarith
  have w657095 : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have w441559 : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [w441559, div_div_eq_mul_div, div_one]
    linarith only [w172889, w653367, w001928]
  have sizes : w991617 (Fintype.card (v973332 dep)) n a e σ :=
    ⟨hb1, (w578199 w713276.some).1.trans_le (w578199 w713276.some).2, ⟨he0, w908112⟩, ⟨w773225, w354342⟩, w657095⟩
  set P := v394629 (Fintype.card (v973332 dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, w469651⟩ := scale _ n a e σ P sizes rfl
  have w280850 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) w911751 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at w280850
  have w083735 : ∀ l, dep l ≤ n := fun l => (w578199 l).2
  have lt : ∀ β : v973332 dep, w957165 dep β < n := fun β => lt_of_lt_of_le β.2 (w578199 β.1.1).2
  obtain ⟨w283160⟩ := ex.blocks (w957165 dep) X lt w405995
  let d : w704127 ζ (σ ^ 2) (w957165 dep) X := ⟨ex, lt, w405995, w283160⟩
  obtain ⟨Y, hY⟩ := w281695 p W n ζ (σ ^ 2) (v973332 dep) (w957165 dep) X d
  obtain ⟨w364621, w351557⟩ := d.w717544 hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (w351557.and (w582376 p (v973332 dep) (w957165 dep) W.M (σ ^ 2) Y.tow207321 P w364621 (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, w188036, hdist, hcell⟩ := cells p ι dep
  have w352303 : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, w489760]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.tow207321 P D (1 / (4 * σ)) w352303 (w469651.trans_le hp) M
  let S : w725681 p dep n a e σ := ⟨w578199, sizes, hp, W.M, Y, w188036, ⟨π, hdist⟩, Z⟩
  have w239323 : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have w399736 : P.Δ = s.ε * P.N := rfl
  have w418352 : 0 < P.N := by rw [hPN]; exact mul_pos s.w161285 w732630
  have w000881 := w671823 d Y hY w228570 w239323 hPN w399736 y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (w919496.w858848 _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w919496.w668624 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w919496.w449074 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [w000881, w000881, w315453]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ w573381 => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * w919496.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ w732630 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w503267 hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, w001928]
    · have hQ' : Q ∈ w240864 p dep (w646443 p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine w376082 ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le w418352.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine w592518 (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le w418352.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.w762771.w053617 w083735]
          refine w573381 _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← w417832 w083735] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [w000881, w000881]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (w300223 e)).map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (w139220 e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (w300223 e)).map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (w756867 K' : ℝ) ≤ k := by
        rw [hK', w935253, w935253]
        exact_mod_cast hwK
      have w032394 : F * ((w756867 K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one w732630]
        have h1 : ((w756867 K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) w503267 (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * w132213 dep n a e - F * ((w756867 K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (w132213 dep n a e - (w756867 K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * w919496.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (w646443 p) dep (w664217 p (w646443 p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [w417832 w083735]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (w816255 (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 w418352) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := w119621 p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.w764462.w350706 (w578199 l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (w344028 _ _ _ hFH)⟩

end w439130.w873140
