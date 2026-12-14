import P.M43362
import P.M18476

namespace w439130.v518328

open MvPolynomial NumberField Height Module w351061 V.w618655

theorem w516400 : w335216 := by
  intro G₀ G G' le hL w727006 w342749 g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.w016201 i g
  have two : g + 2 ≤ G^[1] g := hG.w188650 g
  have hM := hd.1
  have hn := X.v815322
  let P := w933120.v908891 X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), w933120.v169393 X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => w933120.w560023 w (X.w556999 i)
  have size : ∀ b, w854558 g (X.x ∘ X.T) (w933120.v169393 X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := w933120.w009310 X.one b
    rw [hc _ _ X.one]
    exact hX c
  have w091031 : ∀ {s}, v992012 g s → v992012 (G^[5] g) (w933120.v407508 X.x s) := fun h =>
    w586498 (hG.up (hG.v707039 (up 0) (by simp)) (by norm_num)) (w933120.v885381 h)
  have quot : ∀ i, w913216 (G^[5] g) (w933120.v169393 X.x X.x) (aeval X.x (p i) * q / X.v542752 (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : w854558 (G (G^[3] g)) X.w328027.y (aeval X.x (p i) * q / X.v542752 (X.x ∘ X.T) ^ m) := by
      refine (w727006.2.1 X.w328027 _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, w002415,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [w968506 (up 3) hs, w968506 (up 3) (hX b)]
      · refine w586498 ?_ (w248387 (w248387 (w903527 (hd.2.2 i) _) (w721313 _)) (w266155
          ((w951798 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => w721313 _).2 m))
        refine hG.v707039 (hG.up (le_trans (by omega) two) (by norm_num)) (hG.v904578 (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.w654981]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have w641148 : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.v269580 _).le
    rw [← h₅]
    exact w727006.2.2.2.2.1 X.w328027 _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) w641148),
      (Fintype.card_fin _).trans_le (le_trans (by omega) w641148), fun b => w968506 (le_trans (by omega) w641148) (size b)⟩
      h₄ (P.w501751.ge trivial)
  have h₀ := w933120.v164489 hy
  have h₁ := w933120.w177947 hy X.one
  have key := w342749 (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => w933120.v407508 X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact w968506 (up 5) (size b),
      fun j => w091031 (hd.2.1 j).2⟩, hG.up (hG.v707039 (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := w933120.w667821 X.one O b hb
      obtain ⟨u, u₁, w188269, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at w188269, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => w091031 (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (w933120.v407508 X.x (p i)) = _ from w933120.w114992 (fun _ h => h) _]
      field_simp)
    F (w933120.v169393 X.x y) (w933120.w312409 hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.v073861 (hG.v707039
    (hG.w324033 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.w016201 5 _))))
  refine key.imp (fun h => w211533 (hL.le hb (by norm_num)) (by rwa [comp] at h)) fun h => ?_
  have hc : P.w372658 (w933120.v169393 X.x y) = v655071 B e y / d := by
    simp only [Pair.w372658, v655071, P, w933120.w114992 h₀, w933120.w337783 _ X.one h₀ h₁]
    rfl
  simp only [w933120.w114992 h₀] at h
  rw [hc, w933120.w210270 h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.v904578 ((Nat.le_add_left _ _).trans (hG.w016201 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * (v655071 B e y + Real.log |(discr F : ℝ)|) +
    (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y + d * G₀ (G^[5] g + d) ≤ _ by linarith))
  field_simp
  ring

end w439130.v518328
