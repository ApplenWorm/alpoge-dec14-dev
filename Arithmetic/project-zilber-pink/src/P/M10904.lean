import P.M18682
import P.M07667
import P.M58825
import P.M10616

set_option autoImplicit false

noncomputable section
namespace w056784.G
open w810138 w810138.N w299695 w299695.G Matrix

theorem w082190 {k g M : ℕ} (h : v080436 k g M) : w524132 (g + 65536) ∧ (∀ a, 0 < a → a ≤ E k (g + 65536) → a ∣ M) ∧
    E k (g + 65536) ≤ M :=
  ⟨Nat.le_add_left _ _, fun _ h0 l => (Nat.dvd_factorial h0 l).trans h.2,
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)⟩

theorem w422411 (l1 : v804937) (w079641 : v972529) (w367541 : w468798.w153466) (w896944 : w468798.w709517) (w823203 : w468798.w561525) (conn : w468798.w911734) (w584494 : w468798.w998285)
    (p1 : w250134.w047994) {g M R : ℕ} (hM : 0 < M) (hR : w524132 R) (hg : g ≤ R) (w269440 : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M)
    (w627551 : E 4 R ≤ M) : w299695.w767388 g M (E 20 M) := by
  obtain ⟨w418967, hbase, hconj, w240261, hrel⟩ := v417229
  have bM : w524132 M := (hR.E 4).mono w627551
  have w285131 : g ≤ M := (w718892 4 hg).trans w627551
  have w575353 := w546157 g
  have r1 := w517979 hR hg
  have w224354 : v040221 g ≤ M := le_trans (by omega) ((up r1).trans w627551)
  have w187344 : ∀ n, n ≤ E 1 R → w023402 g n * w969275 g ∣ M := fun n hn => w269440 _ (Nat.mul_pos (w856901 g n) (w931955 g))
    (up (j := 2) (w579519 1 1 R ▸ w580827 (hR.E 1) (w718892 1 hg) (by omega) hn))
  obtain ⟨w485701, w747348, w685942⟩ := hbase g (v040221 g) M w575353 hM ((dvd_mul_right _ _).trans (w187344 _ (by omega)))
  obtain ⟨-, w709898, -⟩ := hbase g (8 * v040221 g) M (by omega) hM ((dvd_mul_right _ _).trans (w187344 _ r1))
  have c0 : (0 : ℝ) < 1 / v040221 g := by positivity
  rw [show (1 : ℝ) / ((8 * v040221 g : ℕ) : ℝ) = 1 / v040221 g / 8 by push_cast; ring] at w709898
  have hL : w816164 g M (w102747 g M) := ⟨hM, w485701, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((w418967 g).1 τ hτ).imp fun γ h => (w418967 g).2 _ h, w671528 g _ c0, w709898⟩
  have s1 := (w240261 g).2 M hM (w269440 _ (w240261 g).1 (w873496 w503045 hR hg (v764192 hR)))
  have s2 := w813017 w503045 bM w285131 le_rfl (v764192 bM)
  have w087246 := (hrel g).2 M hM (w269440 _ (hrel g).1 (up (w527805 hR hg)))
  have w105579 : rel g M ≤ E 20 M := up (w687889 bM w285131 le_rfl)
  have e1 : v989340 g (v040221 g) ≤ E 20 M := up (w785350 bM w285131 w224354)
  have w624511 : w494734 w606751.size g M ≤ E 20 M := up s2.1
  have w886459 : w623747 w606751.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := w633640 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (w671802 bM w285131 le_rfl).2
  generalize E 20 M = b at w105579 e1 w624511 w886459 h1 h2 ⊢
  generalize w494734 w606751.size g M = A at s1 w624511
  generalize w623747 w606751.size g = B at s1 w886459
  have e0 : (0 : ℝ) < v989340 g (v040221 g) := Nat.cast_pos.2 (by unfold v989340; positivity)
  have e2 : (v989340 g (v040221 g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have w694113 : 1 / (b : ℝ) ≤ 1 / v989340 g (v040221 g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (w671802 hR hg hg).1).trans w627551, ⟨h1, h2⟩, w269440 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    w994896.w913776 l1 w079641 (fun L h h' => ?_) (hconj g) hM (w187344 1 (by omega)), w468798.w837534 w367541 w896944 w823203 conn w584494 hL,
    ⟨(w418967 g).1, (w418967 g).2, w224354.trans h1⟩, w747348, fun τ hτ => ?_, fun τ k _ c₀ y w456038 w475049 w303567 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨w456038, w475049, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at w475049
    exact ⟨w456038, _, w475049⟩
  · obtain ⟨⟨i, w456038⟩, w475049, w303567⟩ := w685942 τ hτ
    refine ⟨⟨i, w694113.trans w456038⟩, fun i => (w475049 i).trans e2, fun T hT => (w303567 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right w694113
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y w456038 w475049 w303567).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 w624511)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) w886459) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, w603763, w165243⟩ := w087246.1 c
    exact ⟨P, p0, w603763.mono w105579 (pow_le_pow_right₀ one_le_two w105579), fun τ hτ s => w165243 s τ hτ⟩
  · obtain ⟨P, p0, w603763, w165243⟩ := w087246.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ w603763).1.trans w105579), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, w113447, ← det_transpose]
      exact w165243 s τ hτ

def w435721 : Prop := ∀ g M, v080436 5 g M → w299695.w767388 g M (E 20 M)

theorem w256293 (l1 : v804937) (w079641 : v972529) (w367541 : w468798.w153466) (w896944 : w468798.w709517) (w823203 : w468798.w561525) (conn : w468798.w911734) (w584494 : w468798.w998285)
    (p1 : w250134.w047994) {g M : ℕ} (h : v080436 4 g M) : w299695.w767388 g M (E 20 M) :=
  w422411 l1 w079641 w367541 w896944 w823203 conn w584494 p1 h.1 (v080436.w641148 g) (Nat.le_add_right _ _) (fun _ => h.v177035) h.le

theorem w035506 (l1 : v804937) (w079641 : v972529) (w367541 : w468798.w153466) (w896944 : w468798.w709517) (w823203 : w468798.w561525) (conn : w468798.w911734) (w584494 : w468798.w998285)
    (p1 : w250134.w047994) : w435721 := fun _ _ h => w256293 l1 w079641 w367541 w896944 w823203 conn w584494 p1 (h.mono (by norm_num) le_rfl)

theorem w014161 {g M : ℕ} (τ : w300491 g) (c : w529675 g M) (z : Fin g → ℂ) :
    w228282.w642562.w317680 M τ c z = w228282.B.w326395 τ (fun i => ((c i : ℕ) : ℝ) / M) z := by
  refine tsum_congr fun n => ?_
  have ha : (fun j => -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = -w228282.B.v799816 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [w228282.B.v799816]
  have hb : (fun j => ((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = w228282.B.v452230 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [w228282.B.v452230]
  have hu : (fun j => (n j : ℂ) + -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      w228282.B.v722287 n - w228282.B.v799816 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [w228282.B.v799816, w228282.B.v722287, sub_eq_add_neg]
  simp only []
  rw [hu, ha, hb, w228282.B.w741193, neg_dotProduct]
  congr 1; ring

open w810138.w052580 w439130.w611278 MvPolynomial in
theorem w727164 {g M : ℕ} (hM : 0 < M) (hd : w134320 g ∣ M) (f : Option (w468798.w612121 g) → w529675 g M) (c : Fin (g + 2) → w529675 g M) :
    ∃ P : MvPolynomial (Option (w468798.w612121 g) ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ w250134.w418758 P (rel g M) (2 ^ rel g M) ∧
      ∀ τ ∈ w499241 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
        aeval (Sum.elim (fun i => s * w814753 M τ (f i)) fun j => s' * w228282.w642562.w317680 M τ (c j) z) P = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨P, p0, pb, w165243⟩ := (v281166.w791003 v692533 hM hd).2.2.2 (fun i => v157470 (f i))
    fun j => v157470 (c j)
  obtain ⟨R, w575353, w744003, w830936⟩ := w777856 (n := 8 * M ^ 2) (by positivity) p0 (w952414 pb)
    (fun o => (v407895 (Sum.elim f c o))⁻¹) fun o => by rw [inv_pow, w145105, inv_one]
  refine ⟨R, w575353, w744003, fun τ hτ z s s' => w830936 _ ?_⟩
  refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (w165243 ((s, s'), τ, z) hτ)
  rcases o with i | j
  · have := w472814 (f i)
    simp only [Sum.elim_inl, w243383]; field_simp
  · have := w472814 (c j)
    simp only [Sum.elim_inr, w014161, w228282.B.w476058]; field_simp

theorem w387520 {R g D : ℕ} (hR : w524132 R) (hg : g ≤ R) (hD : D ≤ R) : w184017.w761122 g D ≤ E 1 R ∧ w184017.w488999 g D ≤ E 1 R := by
  unfold w184017.w761122 w184017.w488999
  refine ⟨w938564 hR ?_, w938564 hR ?_⟩
  all_goals repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

theorem w585278 (l1 : v804937) (w079641 : v972529) (w367541 : w468798.w153466) (w896944 : w468798.w709517) (w823203 : w468798.w561525) (conn : w468798.w911734) (w584494 : w468798.w998285)
    (p1 : w250134.w047994) (hq : ∀ g M, 0 < M → ∀ T, T ∈ w102747 g M ↔ w527224.w590911 T) (w596958 : w961974) (eqn : w665263) (ht : w636366) : w638137 := by
  intro g M h
  obtain ⟨hR, w269440, w022956⟩ := w082190 h
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have hM := h.1
  generalize g + 65536 = R at hR w269440 w022956 hg
  have w113447 := w422411 l1 w079641 w367541 w896944 w823203 conn w584494 p1 hM hR hg (fun a h0 l => w269440 a h0 (up l)) ((up le_rfl).trans w022956)
  have bM : w524132 M := (hR.E 6).mono w022956
  have w285131 : g ≤ M := (w718892 6 hg).trans w022956
  obtain ⟨e1, -⟩ := w596958 g M _ w113447
  have lv : w527224.v080436 g M := ⟨dvd_trans ⟨4, rfl⟩ w113447.dvd, ⟨_, w113447.w441847, hq g M hM⟩, w113447.w670872, _, e1⟩
  have e2 := eqn g M _ w113447 lv
  rw [w579519] at e1 e2
  have w900349 : ∀ k, 50 ≤ k → w534818 g M (E k M) := fun k hk =>
    ⟨w113447.mono (w848451 (by omega) M), e1.mono (w848451 hk M), e2.mono (w848451 (by omega) M)⟩
  have h1 := ht g M _ lv (w900349 55 (by norm_num))
  rw [w579519] at h1
  have r1 := w517979 hR hg
  obtain ⟨w247127, w187560⟩ := w387520 (D := v040221 g) (hR.E 1) (w718892 1 hg) (by omega)
  rw [w579519] at w247127 w187560
  have lw := w184017.w700193 (C := (E 95 M : ℕ)) (w546157 g) ((up w247127).trans w022956) (Nat.cast_le.2 (w718892 95 ((up w187560).trans w022956)))
  have w105579 : rel g M ≤ E 95 M := up (w687889 bM w285131 le_rfl)
  refine ⟨⟨w900349 95 (by norm_num), h1⟩, ⟨w113447.w441847, ⟨one_div_pos.2 (Nat.cast_pos.2 (w546157 g)), fun τ hτ =>
    (w113447.red.1 τ hτ).imp fun γ h => w113447.red.2.1 _ h⟩, w113447.base, ⟨_, Nat.cast_pos.2 (hM.trans_le (w633640 95 M)), lw⟩, w113447.w670872⟩,
    lw, fun f c => ?_⟩
  obtain ⟨P, p0, w603763, w165243⟩ := w727164 hM (w269440 _ (w844892 g).1 (up (w527805 hR hg))) f c
  exact ⟨P, p0, w603763.mono w105579 (pow_le_pow_right₀ one_le_two w105579), w165243⟩

end w056784.G
