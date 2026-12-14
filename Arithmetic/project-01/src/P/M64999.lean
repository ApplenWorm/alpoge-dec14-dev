import P.M10298
import P.M29489
set_option autoImplicit false

open w249175 w249175.P.w838839 Matrix in
theorem w249175.P.w173253 (w661475 : w249175.w573538) (hk : w249175.w678707) (ql : w249175.v675595) (mod : w249175.v824674) (w309444 : w249175.w741569) (w718030 : w249175.w245643) (w626871 : w249175.w183713) (w892324 : w249175.w697855) (ker : w249175.w220639) (w405855 : w249175.w640954) (w651116 : w249175.w640528)
    (w224877 : w249175.w951194) (w524954 : w249175.w949863) : w249175.w944365 := by
  intro ι T D _ _ _ k R β x ξ τ M d S t hd t0 w379032 hS w807418 iso
  obtain ⟨L, G₀, E, -, hL⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨⟨-, pr⟩, hq⟩ := w309444 ι T D k R β x ξ τ M L G₀ E
  obtain ⟨w087246, -, w358612⟩ := ql T _ pr
  have := M.fd
  have d1 : 1 ≤ d := (Module.finrank_pos (R := ℚ) (M := k)).trans_le hd
  have r1 := M.le.1
  replace w718030 := w718030 ι T D k R β x ξ τ M
  replace ker := ker ι T D k R β x ξ τ M
  replace w405855 := w405855 ι T D k R β x ξ τ M
  replace w651116 := w651116 ι T D k R β x ξ τ M
  replace w224877 := w224877 ι T D k R β x ξ τ M
  replace w524954 := fun g (k₁ : w036667) (_ : NumberField k₁) F => w524954 ι T D k R β x ξ τ M g k₁ F (w731930 9 R)
  beta_reduce at w718030 ker w405855 w651116 w224877 w524954 hq hL
  have m := fun j j' h => w661475.1 j j' R R h le_rfl
  have c0 := w661475.2.1 3 R
  have c1 := m 1 3 (by omega)
  have c2 := m 2 3 (by omega)
  have w905775 := m 4 6 (by omega)
  have w383179 := m 6 9 (by omega)
  have w550517 := (w838839.w401430 (show 10 ≤ w731930 3 R by omega)).trans ((w661475.2.2.1 3 R _ le_rfl).trans (m (3 + 1) 9 (by omega)))
  have w548892 := w661475.2.1 6 R
  have g1 := lt_ack_right 7 (w731930 9 R)
  have g2 : _ ≤ ack 8 R := (w661475.2.2.1 8 _ _ (le_self_add.trans (w661475.2.1 8 (ack 7 (w731930 9 R))))).trans (w661475.2.2.2.2.2 7 R (by omega) (by omega)).2
  generalize ack 7 (w731930 9 R) = G at w524954 g1 g2
  generalize ack 8 R = W at g2 ⊢
  generalize w731930 9 R = κ at w524954 w383179 w550517 g1
  generalize w731930 6 R = e₆ at ker w905775 w383179 w548892
  generalize w731930 4 R = e₄ at w224877 w905775
  generalize w731930 3 R = c at w718030 hq c0 c1 c2 w550517
  generalize w731930 2 R = w₂ at w651116 c2
  generalize w731930 1 R = w₁ at w405855 hL c1
  clear m w661475
  replace c0 : R + 16 ≤ c := by omega
  replace w548892 : 1 ≤ e₆ := by omega
  have w421463 : c ≤ c ^ 3 := Nat.le_self_pow three_ne_zero c
  have C1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have w172155 : (4 : ℝ) ≤ G := by exact_mod_cast (by omega : 4 ≤ G)
  have w400965 : (0 : ℝ) < G := by linarith
  have wd : ∀ e ≤ G, ∀ b, b ∈ w034899 e x {a | a ∈ AddSubgroup.closure S ∧ w626589 (ht ∘ x) a ≤ ((G : ℝ) ^ (2 * G)) ^ 2 * t} := fun e he b p hp => by
    have u : ∀ y : ι → Q, (fun r : (Fin e → ι) × (Fin 0 → ι) => p r.1) ⬝ᵥ w249175.w401430 (v454453 e y) (v454453 0 y) = p ⬝ᵥ v454453 e y := fun y => by
      simp [dotProduct, w249175.w401430, v454453, Fintype.sum_prod_type]
    refine w807418 b e p fun a s => (u _).symm.trans (w626871 ι ι T x x _ _ e 0 _ S E.w778835 E.w778835 (fun w r => (u _).trans (hp w ⟨?_,
      (w358612 S _ t t0 (fun a s => (hS a s).2) w r).trans (mul_le_mul_of_nonneg_right (v945348 (by omega) he (by omega)) t0)⟩)) a s)
    obtain ⟨l, -, h, rfl⟩ := r
    exact list_sum_mem fun b hb => (h b hb).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  have w966260 : (1 : ℝ) ≤ (G : ℝ) ^ (2 * G) := one_le_pow₀ (by linarith)
  obtain ⟨w617143, w020316, w209388⟩ := w986759 (c := c) (R := G) (E := e₆) (by omega) (by omega) d1 (by omega) (by omega) le_rfl (by omega) g2
  have w512847 : ((16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 : ℕ) : ℝ) = 16 * c ^ 2 * G ^ 2 * ((G : ℝ) ^ (2 * G)) ^ 2 * d ^ 3 := by push_cast; rfl
  generalize 16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 = Z at w617143 w020316 w209388 w512847
  generalize (G : ℝ) ^ (2 * G) = N at wd w966260 w512847
  have eq : ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : w036667) (H : ℝ), 0 ≤ H → (∀ a ∈ AddSubgroup.closure S, w626589 (ht ∘ x) a ≤ 4 * (N ^ 2 * t) → w878349 k₁ (g (x a)) ∧ ht (g (x a)) ≤ H) →
      w632181 ξ (c * (c * (H + 1) + 1)) ∧ ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, w231743 k₁ (F i)) ∧ ∀ a, w478944 (F *ᵥ v454453 4 (g (x a))) (g (x (2 • a))) := fun g k₁ H H0 h =>
    (w651116 g k₁ _ H (wd (2 * R) (by omega)) fun a ha n hn => h _ (nsmul_mem ha.1 n) (((congrArg _ (natCast_zsmul a n)).symm.trans (w087246 n a)).trans_le (v224196 hn (by positivity) ha.2))).imp_left
      fun j n a => ((w718030 _ j).2 n a).trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c2) (by linarith)) le_rfl) c.cast_nonneg)
  have w163234 : ∀ y : ι → Q, w878349 ⊤ y := fun y => ⟨y, fun _ => IntermediateField.mem_top, 1, one_ne_zero, (one_smul _ _).symm⟩
  have n0 : ∀ H, w632181 ξ H → 0 ≤ H := fun H j => (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 := (hk _ Unit (co L G₀) 0).1
  obtain ⟨V, w888800, w224538⟩ : ∃ V, w632181 ξ V ∧ ∀ H, w632181 ξ H → V ≤ H := ⟨sInf {H | w632181 ξ H}, fun n a => le_csInf ⟨_, (eq (.refl _ _) ⊤ (4 * (N ^ 2 * t) + c * (ht (co L G₀) + 1)) (by positivity)
    fun a _ l => ⟨w163234 _, (hq a).trans (add_le_add l le_rfl)⟩).1⟩ fun H j => j n a, fun H j => csInf_le ⟨0, n0⟩ j⟩
  have w105420 := n0 V w888800
  have w247127 : (w₁ : ℝ) ≤ c := Nat.cast_le.2 c1
  obtain ⟨u1, w780697, w991243⟩ := v184954 C1 w247127 w105420 (hL V w888800)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * c ^ 2 * (V + 1) := ⟨_, rfl⟩
  rw [← hU] at u1 w780697 w991243
  have w942729 : w943200 k x S t U := ⟨t0, w780697, hS, fun a => (hq a).trans (add_le_add le_rfl u1)⟩
  have w970999 : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  have key : V ≤ Z ^ e₆ * (t + 1) := not_lt.1 fun h => by
    obtain ⟨ω, rfl⟩ : ∃ ω : ℝ, G * ω = V := ⟨V / G, mul_div_cancel₀ _ w400965.ne'⟩
    obtain ⟨w747348, w583709, w462446, w810668, w623347⟩ := w641148 (κ := κ) C1 (by exact_mod_cast w550517) w172155 w966260 (Nat.one_le_cast.2 d1) t0 w512847 hU
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ w970999 (by omega)) (by linarith)).trans h.le)
    have w122350 : 0 ≤ U / Z := div_nonneg (by linarith) (by linarith)
    obtain ⟨k₁, w086941, w219224, fx, w398810⟩ := w892324 k (U / Z) M.fd w122350
    obtain ⟨g, a1, -, a2⟩ := w405855 S t U w942729 w807418
    have w628036 := a2 k₁ fun z hz f => fx z hz fun s w456816 => f s (iso s (ker s Z S t U w379032 (by omega) w942729 (h.le.trans w991243) w456816))
    have hb : ∀ a, w626589 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * (G * ω) := fun a l =>
      ((a1 _).trans (add_le_add ((w942729.2.2.2 a).trans (add_le_add l le_rfl)) (mul_le_mul_of_nonneg_right w247127 (by linarith)))).trans w810668
    obtain ⟨F, f1, f2⟩ := (eq g k₁ _ (mul_nonneg κ.cast_nonneg w105420) fun a ha l => ⟨w628036 a ha, hb a (l.trans w462446)⟩).2
    obtain ⟨g', hg⟩ := w524954 g k₁ w086941 F ω (by omega) f1 f2 (v957260 (IntermediateField.finrank_le_of_le_right w219224) hd w122350 w398810 w747348)
      (fun b p hp => wd G le_rfl b p fun a ha => hp a ⟨w628036 a ha.1, (mul_le_mul_of_nonneg_left ha.2 w400965.le).trans w583709⟩) hb
    exact w623347.not_ge (w224538 _ (eq g' ⊤ _ (div_nonneg w105420 κ.cast_nonneg) fun a ha l => ⟨w163234 _, hg a (w628036 a ha) (l.trans w462446)⟩).1)
  obtain ⟨f1, f2⟩ := small (d := d) C1 (by exact_mod_cast w020316) (Nat.cast_le.2 (by omega)) (by omega) w905775 t0 key fun l =>
    (w224877 (Z ^ (e₆ + 1)) S t U w942729 (((add_le_add (Nat.cast_le.2 hd) hU.le).trans l).trans_eq (Nat.cast_pow _ _).symm) w807418).trans_eq (by rw [Nat.cast_pow])
  have w574720 : (Z : ℝ) ^ (e₆ + 1) ^ 2 * t ≤ (2 * d) ^ W * t := mul_le_mul_of_nonneg_right (by exact_mod_cast w209388) t0
  exact ⟨f1.trans w574720, fun n a => (w888800 n a).trans (f2.trans w574720)⟩
