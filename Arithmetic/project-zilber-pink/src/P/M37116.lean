module
public import P.M50202
public import P.M45469
public import P.M98603
public import P.M38796
public import P.M81228
public import P.M89322
public import P.M55214
public import P.M03656
public import P.M74954

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.w452109

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w982446 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.v753664 ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.v753664 ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem w762646 {w : w178017 L} {ω : v052466} {S₁ S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.v753664 ω S₁ n a β q B e) (h₁ : 1 ≤ S₁)
    (h₂ : S₁ ≤ S) : w.v753664 ω S n a β q B e := fun X hX => w178017.w463243.v563462 h₁ h₂ (h X hX)

theorem w661193 (h : w127755 L) : w222413 L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3000 * (c + 1) ^ 2 + 60000, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg w798550 hT hTS w223238 w981415 hj hjn hlo hX hlh hY hΛ hq w679150
  set C : ℕ := 3000 * (c + 1) ^ 2 + 60000 with w517777
  have hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C := le_rfl
  clear_value C
  have w821773 : 1 ≤ C := by omega
  have w772902 : c ≤ C := by
    have : c + 1 ≤ (c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have w971163 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w958299 : (Fintype.card w.D : ℝ) ≤ T := w.w949725.w242273.trans w798550
  have w938553 : ∀ x : ℝ, 0 ≤ x → x ≤ T ^ 12 → (Fintype.card w.D : ℝ) * x ≤ T ^ 24 := fun x hx0 hx =>
    calc (Fintype.card w.D : ℝ) * x ≤ T * T ^ 12 := mul_le_mul w958299 hx hx0 w404670.le
      _ = T ^ 13 := by ring
      _ ≤ T ^ 24 := pow_le_pow_right₀ w857782 (by norm_num)
  have w881279 : w.w809109 ^ 10 ≤ T ^ 24 :=
    (pow_le_pow_left₀ (by linarith [w.w949725.hundred]) w798550 10).trans (pow_le_pow_right₀ w857782 (by norm_num))
  have w078799 : w.w809109 ≤ T ^ 2 := w798550.trans (le_self_pow₀ w857782 (by norm_num))
  obtain ⟨w364377, w517172, w492727, w053764, w785646⟩ := w028157 w821773 hS hhi (hj.trans hjn) w981415 hY hq w679150
  have w415066 : (j : ℝ) ≤ T := le_trans (by exact_mod_cast hjn) w517172
  obtain ⟨w104535, w957625, w513598, w934121, w648064, w294541, w283677, h12⟩ := w636412 hC hT w364377 hTS hhi w785646 hS
  have w870564 : w.w913560 ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨w104535, w957625, w513598, w934121.trans hΛ⟩, hreg.2.1, w881279⟩
  obtain ⟨w443466, w347809, w486862, w971654, w497236, w681963⟩ := w182443 hT w415066
  set N : ℕ := (4 * j + 2) ^ 3 with w902749
  set B : ℕ := ⌈300 * (N : ℝ) * T ^ 3⌉₊ with w332491
  set n' : ℕ := 2 * B + 5 with w938346
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hsq : Real.sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have w993550 : (n' : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ w486862.trans (pow_le_pow_right₀ w857782 (by norm_num))
  have w198819 : (N : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ w443466.trans (pow_le_pow_right₀ w857782 (by norm_num))
  have w338687 : w.w183439 ω Y ((T ^ 24) ^ c)⁻¹ := w178017.w183439.mono w (by
    apply inv_anti₀ (by positivity)
    calc (T ^ 24) ^ c ≤ S ^ c := pow_le_pow_left₀ (by positivity) w648064 c
      _ ≤ S ^ C := pow_le_pow_right₀ (by linarith) w772902) w223238
  have w443280 : (n : ℝ) * (S ^ C)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc (n : ℝ) ≤ T := w517172
      _ ≤ T ^ C := le_self_pow₀ w857782 (by omega)
      _ ≤ S := hTS
      _ ≤ S ^ C := le_self_pow₀ (by linarith) (by omega)
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * (Y : ℝ) ^ n := fun P hP =>
    w481702 (hj.trans hjn) (by positivity) (by positivity) w443280 (by positivity) (w223238.1 P hP).2
  have w722820 : 1 ≤ Y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Y)
  set s : ℕ := ⌈T ^ 24⌉₊ with w039754
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have w026006 : T ^ 24 ≤ (s : ℝ) := Nat.le_ceil _
  set q₀ : ℕ := max q (8 * (2 * Y) ^ n') * s ^ 20 with w996120
  set q₁ : ℕ := q₀ * s ^ 40 with w414468
  have w565925 : 0 < q₀ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (le_max_right _ _)) (pow_pos hs0 _)
  have w684007 : 0 < q₁ := Nat.mul_pos w565925 (pow_pos hs0 _)
  have : NeZero q₀ := ⟨w565925.ne'⟩
  have : NeZero q₁ := ⟨w684007.ne'⟩
  have w049342 : (q₀ : ℝ) = max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by
    simp only [w996120]; push_cast; rfl
  have w668968 : (q₁ : ℝ) = (q₀ : ℝ) * (s : ℝ) ^ 40 := by simp only [w414468]; push_cast; rfl
  have w261834 : Real.log q₁ ≤ T ^ 12 := w154249 hT w679150 (by linarith) w492727 w486862
  have w923605 : (q₀ : ℝ) ≤ q₁ := by
    rw [w668968]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs0))
  have w720522 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ q₀ := by
    intro P hP'
    rw [w049342]
    calc 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ 8 * (2 * Y) ^ n' * (s : ℝ) ^ 20 := by
          gcongr; exact (hP P hP').1
      _ ≤ max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by gcongr; exact le_max_right _ _
  have w236672 : w.w323743 ω (T ^ 24) n (fun _ : Unit => q) := by
    intro _
    refine ⟨?_, fun P hP' => ?_⟩
    · have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact w938553 _ (Real.log_natCast_nonneg q)
        (((Real.log_le_iff_le_exp w190203).mpr w679150).trans (le_self_pow₀ w857782 (by norm_num)))
    · calc 4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * (Y : ℝ) ^ n) * (T ^ 24) ^ 20 := by
            gcongr; exact (hP P hP').2
        _ = (Y : ℝ) ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ (Y : ℝ) ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq
  have w224084 : w.w323743 ω (T ^ 24) n' (fun _ : Unit => q₀) := fun _ =>
    ⟨w938553 _ (Real.log_natCast_nonneg q₀)
      ((Real.log_le_log (by exact_mod_cast w565925) w923605).trans w261834), fun P hP' => le_trans (by gcongr; norm_num) (w720522 P hP')⟩
  have w377801 : w.w323743 ω (T ^ 24) n' (fun _ : Unit => q₁) := fun _ =>
    ⟨w938553 _ (Real.log_natCast_nonneg q₁) w261834, fun P hP' => ((w224084 ()).2 P hP').trans w923605⟩
  have w598480 : (q : ℝ) * (T ^ 24) ^ 20 ≤ q₀ := by
    rw [w049342]; gcongr; exact le_max_left _ _
  have w582541 : (q₀ : ℝ) * (⌈T ^ 24⌉₊ : ℝ) ^ 40 ≤ q₁ := w668968.symm.le
  have w780414 : Real.log Y ≤ T ^ 2 := by
    calc Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ T := w492727
      _ ≤ T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have hL2 : (2 : ℝ) ≤ T ^ 2 := (by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ w857782 (by norm_num))
  have w109975 : 2 * B + 5 ≤ n' := w938346.ge
  have one : ∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (T ^ 24) ^ c ≤ k → ((k : ℝ) * T ^ 24) ^ c ≤ lam / k →
      lam ^ c ≤ Y → lam ≤ hi * (T ^ 24) ^ (c + 2) →
      w.v753664 ω (T ^ 24) n' (fun _ (_ : Unit) => v872073 (w648824.w464261 (lam / k) lam) (1 / (2 * (B : ℝ))) N)
        β (fun _ : Unit => q₁) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    intro lam k w605702 hk w578897 w053627 w239942 w667311
    have w491648 : lam ^ 3 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by
      gcongr
      exact w667311.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith))
    have w907166 := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k q₁ w870564 w078799 w338687
      hL2 w283677 w294541 w780414 w347809 w109975 w993550 w198819 w578897 w053627 w239942 w491648 w377801 (one_le_pow₀ w857782) w261834 hsq.ge
    have heq : w063852 k lam = w648824.w464261 (lam / k) lam :=
      funext fun μ => (w648824.w997753 w605702 (by omega) μ).symm
    rw [heq] at w907166
    exact w982446 w907166 (by gcongr) le_rfl
  set m : ℕ := ⌈(T ^ 24) ^ c⌉₊ with w358442
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have w651947 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have w622857 : ∀ x : ℝ, x ≤ 8 * T ^ 5 * hi → x ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
    intro x hx
    have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) :=
      (pow_le_pow_right₀ w857782 (by norm_num : 5 ≤ 24)).trans (le_self_pow₀ (by linarith) (by omega))
    calc x ≤ 8 * T ^ 5 * hi := hx
      _ = hi * (8 * T ^ 5) := by ring
      _ ≤ hi * (66 * (T ^ 24) ^ (c + 1)) := by gcongr; linarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by ring
  have w578897 : ∀ k : ℕ, (T ^ 24) ^ c ≤ k → 1 ≤ k := fun k hk => by exact_mod_cast w651947.trans hk
  have hlH : lo ≤ 8 * N * hi := hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have w509751 : 8 * (N : ℝ) * hi ≤ 8 * T ^ 5 * hi := by gcongr
  obtain ⟨w119855, w775326, w050718⟩ := w164552 (c := c) hT w971163 hlH w509751
  obtain ⟨w514588, w043231, w314642⟩ := w744814 hC hT w648064 hlo hlh hX hY (by positivity) w775326 w050718 (w622857 _ w509751)
  have w091241 := one _ _ (by positivity) (w578897 _ w119855) w119855 w514588 w043231 w314642
  have hH := w648824.w811488 w971163 (by positivity : (0 : ℝ) < 8 * N * hi) hm1 rfl
  have w898940 : lo ≤ 2 * hi := by linarith
  have w435257 : 2 * hi ≤ 8 * T ^ 5 * hi := by
    have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ w857782
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨w721042, w315701, w015004⟩ := w164552 (c := c) hT w971163 w898940 w435257
  obtain ⟨w710169, w478735, w281662⟩ := w744814 hC hT w648064 hlo hlh hX hY (by positivity) w315701 w015004 (w622857 _ w435257)
  have w126757 := one _ _ (by positivity) (w578897 _ w721042) w721042 w710169 w478735 w281662
  have hU := w648824.w811488 w971163 (by positivity : (0 : ℝ) < 2 * hi) hm1 rfl
  obtain ⟨w831488, w482157, w643367, w229907, w327293⟩ := w455555 (c := c) hT w971163 hlh
  set w429742 : ℕ := 8 * ⌈hi / lo⌉₊ * m + 1 with w040022
  have w760209 : (w429742 : ℝ) ≠ 0 := by positivity
  have hLc := w648824.w764567 w971163 hlh w831488
  set w951282 : ℝ := 2 * lo * (1 - 1 / (w429742 : ℝ)) with w227569
  have w262778 : (w429742 : ℝ) * w951282 / w429742 = w951282 := mul_div_cancel_left₀ _ w760209
  have w788170 : lo / (4 * (T ^ 24) ^ c) ≤ (w429742 : ℝ) * w951282 / w429742 := by
    rw [w262778]; exact (div_le_self w971163.le (by linarith)).trans w229907
  obtain ⟨w336675, w078799, w977374⟩ := w744814 hC hT w648064 hlo hlh hX hY (hLc.1.trans hLc.2.1) w643367 w788170 w327293
  have hLr := one _ _ (hLc.1.trans hLc.2.1) (w578897 _ w482157) w482157 w336675 w078799 w977374
  rw [w262778] at hLr
  have w579418 : ∀ {t lam : ℝ}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      v872073 (w648824.w464261 t lam) (1 / (2 * (B : ℝ))) N i μ = 0 := by
    intro t lam ht w326185 i hi μ
    show (w825613.v872073 (w648824.w464261 t lam μ) (1 / (2 * (B : ℝ))) N i).toNNReal = 0
    rw [w825613.w088863 (w648824.w138948 ht w326185 μ) (by omega : 1 ≤ B) N (by omega : B ≤ i)]
    simp
  have w157548 : ∀ {lam : ℝ} {k : ℕ}, 0 < lam → 1 ≤ k → lam / k ≤ lam := fun hl hk =>
    div_le_self hl.le (by exact_mod_cast hk)
  have hz : ∀ i, n' ≤ i → ∀ μ, v872073 (w648824.w464261 (8 * N * hi / _) (8 * N * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      v872073 (w648824.w464261 (2 * hi / _) (2 * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      v872073 (w648824.w464261 w951282 (w429742 * w951282)) (1 / (2 * (B : ℝ))) N i μ = 0 := fun i hi μ =>
    ⟨w579418 hH.1 (w157548 (by positivity) (w578897 _ w119855)) i hi μ, w579418 hU.1 (w157548 (by positivity) (w578897 _ w721042)) i hi μ,
      w579418 hLc.1 hLc.2.1.le i hi μ⟩
  obtain ⟨hfG, w860469, hf1, hfe⟩ := w735426 (N := N) hC hT hhi w443466 w415066
  have hde : (0 : ℝ) < 1 / (12 * T ^ 3) := by positivity
  have w625360 : 1 / (12 * T ^ 3) ≤ (1 : ℝ) / 10 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ w857782
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have w150941 := w.w632578 w870564 hj hjn w971654 w971163 hlh hde w625360 w497236 (by positivity) w681963
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc hz w377801 w224084 w236672 w582541 w598480 w720522 (by positivity) hfG
    (by positivity) hf1 w091241 w126757 hLr
  exact w982446 (w762646 w150941 (by linarith) w648064) w860469 hfe

end w883580.Field.v690086
