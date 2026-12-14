import P.M68862
import P.M91314
import P.M18476

namespace w439130.w402975

open MvPolynomial NumberField Height Module w351061 V.w618655 v518328

def w711029 (G : ℕ → ℕ) : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : w379801 M) (q : X.K), v999155 g B e p → X.v074912 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → w854558 g (X.x ∘ X.T) q → (∀ i, X.w884518 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y →
    w536890 (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * v655071 B e y + (k + 1) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem w893962 {G₀ G G' : ℕ → ℕ} (le : ∀ b, G₀ b ≤ G b) (hL : Lift G G') (w727006 : v074912.v602443 G)
    (w342749 : w534333.w386600 G₀) : w711029 G' := by
  intro g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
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
      (Fintype.card_fin _).trans_le (le_trans (by omega) w641148),
      fun b => w968506 (le_trans (by omega) w641148) (size b)⟩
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
  refine key.imp (fun h => w211533 (hL.le ((le _).trans (hG.v073861 (i := 5) le_rfl)) (by norm_num))
    (by rwa [comp] at h)) fun h => ?_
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
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (w859535 F))
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * v655071 B e y + (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y +
    d * G₀ (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) ≤ _ by linarith))
  field_simp

theorem w959247 {G G' : ℕ → ℕ} (hL : Lift G G') (w342749 : w711029 G) (small : w148162 G) :
    w156824 G' := by
  intro g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.w016201 i g
  have two : g + 2 ≤ G^[1] g := hG.w188650 g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.v904578 (le_trans (by omega) two) (le_trans (by omega) two)
  have w266215 : j * g ≤ G^[3] g := hG.v904578 j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) w266215
  have hd' := hd.pow j (up 3) w266215
  obtain ⟨L, q', L₀, L₁, hq', hs, w371618⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3))
    hw ne (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.v073861 le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.v269580 _).trans_le four
  have key := w342749 (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.v904578 L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.v904578 succ L₄)) ne hq'
    (w968506 (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using w371618 i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.v073861 (hG.v707039
    (hG.w324033 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.w016201 5 _)))) (by norm_num)
  refine key.imp (w211533 (hL.le (hG.v073861 (i := 5) le_rfl) (by norm_num))) fun h => ?_
  rw [w867104, w867104] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have w298992 : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have hc := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (w859535 F))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← w298992]
    ring
  push_cast
  nlinarith

end w439130.w402975
