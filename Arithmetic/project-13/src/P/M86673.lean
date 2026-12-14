import P.M89658
import P.M40766
import P.M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w738851 (h : L.v502187) : (2 : ℝ) ≤ L.U := by
  have w715732 : (100 : ℝ) ≤ L.U := by exact_mod_cast h.w883062.1
  linarith

private theorem w911372 (h : L.v502187) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (w738851 h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (w738851 h)) hk.ne')

private theorem v523752 (h : L.v502187) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (w738851 h))

private theorem w582702 (h : L.v502187) : (1 : ℝ) ≤ L.S.lam := (v523752 h 30).trans h.lam.1

private theorem w010460 (h : L.v502187) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem w312673 (h : L.v502187) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (w010460 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem w058989 (h : L.v502187) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (w010460 h)

private theorem w738150 (h : L.v502187) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (w010460 h)) (v523752 h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (w312673 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [w140411.top]; ring

private theorem w421328 (h : L.v502187) {y : A.M.F} {E : ℝ} (hy : A.v011500 L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.w135607 y := by
  obtain ⟨fin, w501155, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.w392597 :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.w883062.1]) 15)).trans h.low.1
  have w866059 : 2 * L.top ≤ L.S.w806956 :=
    (mul_le_mul_of_nonneg_right (w911372 h (by norm_num : 0 < 16)) (w058989 h)).trans
      h.low.2.1
  exact ⟨fin, w904492.w327685.mono w501155 hρ, hD.trans (hE.trans w866059)⟩

private theorem w672514 (h : L.v502187) : L.S.w894435 ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (w312673 h)
  have hR : (1 : ℝ) ≤ L.S.w392597 := by exact_mod_cast L.S.one_le
  have w015004 : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [w738851 h]) 3
  have hsq : (L.S.w392597 : ℝ) ^ 2 ≤ (L.S.w392597 : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have w498488 : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := w911372 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this w015004.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 3 := by positivity
  have w513829 : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (w010460 h) (one_le_pow₀ (w582702 h))
  rw [w140411.h, le_div_iff₀ w015004, v501792.w894435]
  calc 2 * L.S.c₀ * (L.S.w392597 : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) := mul_le_mul_of_nonneg_right w498488 hc₀
    _ ≤ L.J := h.w194281
    _ ≤ _ := w513829

private theorem w345936 (h : L.v502187) : L.S.v159054 ≤ L.ε / 2 := by
  have w072795 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [w738851 h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [w140411.ε, le_div_iff₀ w072795]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (w911372 h (by norm_num)) w072795.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem w865472 (h : L.v502187) (h0 : 0 ≤ L.S.w456622) : L.S.w456622 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (v523752 h 15)).trans h.w456622.1

private theorem w596169 (h : L.v502187) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.w794754 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.w794754 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.w794754 - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (w911372 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.w987722.2.2.1

private theorem w228044 (h : L.v502187) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (w596169 h hk)
  have : 0 ≤ (n : ℝ) * L.S.w794754 := mul_nonneg (Nat.cast_nonneg _) h.w987722.2.2.2.1
  linarith

theorem w891011 : w919908 := by
  intro w411657 transfer w475736 w499570 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z w512847
  have K := w411657 L.S
  have w786556 : w931289 (Z ∘ Sum.inl) z 0 := w439130.E.w730737.1 Z _ 0 w512847 .inl
  have w637451 : w931289 (Z ∘ Sum.inr) z' 0 := w439130.E.w730737.1 Z _ 0 w512847 .inr
  obtain ⟨y₁, obj₁, w982366⟩ := lift _ w786556
  obtain ⟨y₂, obj₂, w777263⟩ := lift' _ w637451
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.w361913
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.w361913
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.w361913
  have ht := ok.ht
  have w460537 : L.S.w135607 y₁ := w421328 hL obj₁ (by linarith [w738150 hL hc₁])
  have w738821 : L.S.w135607 y₂ := w421328 hL obj₂ (by linarith [w738150 hL hc₂])
  obtain ⟨w335265, w734449, w620629⟩ := transfer L.S y₁ y₂ w460537 w738821
  have rep : L.S.w710721 Z (w286084 w w') (w272303 a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.v159054) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.w456622) := by
    refine K.mono (K.and (K.and w982366 w777263) w620629) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := w499570 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => w512847.1 _) (fun α => w512847.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, w305471⟩ := r
    refine ⟨fr, fun E hE => w305471 E ?_⟩
    obtain ⟨u, w855738⟩ := hE
    exact ⟨u, w855738.trans (by linarith [hL.w987722.1])⟩
  have w002935 : L.S.w889322 Z L.π := by
    intro P hP
    obtain ⟨E, u, w855738⟩ := (w475736 Z _ L.x w512847).1 L.S ok.w641148 P hP
    exact ⟨E, u, w855738.trans (w596169 hL ok.card)⟩
  obtain ⟨g, hg⟩ := (w475736 Z _ L.x w512847).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : v987712 (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [v987712]
  rw [e] at hg
  have off : w932892 (w060389 g (v987712 id Z)) Z L.π := le_trans hg (w228044 hL ok.card)
  have w348618 : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [w672514 hL]
  obtain ⟨w342715, -, -⟩ := obj₁
  obtain ⟨w217880, -, -⟩ := obj₂
  obtain ⟨y, w926196, w099973⟩ := finish L hL Z Z id (w286084 w w') (w286084 w w')
    (w272303 a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.v159054) (c * L.μ₁ + c' * L.μ₁ + L.S.w456622)
    one_pos (w342715.box w217880) w348618 (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) w002935 w512847.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, w926196, K.mono w099973 (by push_cast; linarith [w865472 hL w734449]) fun P _ hq => ?_⟩
  obtain ⟨fr, w305471⟩ := hq
  exact ⟨fr, fun E hE => (w305471 E hE).trans (by push_cast; linarith [w345936 hL])⟩

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w153885)
open w439130.E.w816080 (v987712)

namespace w224037

variable {𝒜 : Type}

def w063006 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem w083827 (u : ℕ) : w446596 (w063006 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [w063006, Pi.add_apply]
    ring
  · funext α
    simp [w063006]

theorem w302629 [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    w673423 (w063006 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨w083827 u, fun _ v => ?_⟩
  simp only [v489398, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w063006,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem w469701 {β : Type} [Fintype β] {V : β → v936915} {w : β → ℝ} {I : Finset v642603}
    (h : w153885 V w I) : w931289 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, w883264])⟩

end w224037

open w224037 in
theorem w732355 : w053869 := by
  intro w411657 w929565 w475736 w666226 finish A n L hL 𝒜 _ _ z z₁ w a u D c w112801 hu hz hlift
    Z w512847
  obtain ⟨-, -, -, -, -, -, -, w101481, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    w875376, -, -, -, w072029⟩ := w439130.E.w730737
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w462571 : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast w112801.card
  have w354342 : Real.exp (-L.x) ≤ Real.exp (n * L.S.w794754 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.w987722.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have w300820 := hL.w987722.2.2.1
  have w132578 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have w595136 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.w794754 - L.x)).le
  have w740289 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.w794754 - L.x) :=
          mul_le_mul h1 w354342 (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := w300820
  have w949001 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π := by
    refine le_trans ?_ w300820
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have w513829 : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold w140411.h; positivity
  have hε : 0 ≤ L.ε := by unfold w140411.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.w456622.2.2.1
  obtain ⟨V, I, -, hV⟩ := w101481 (∅ : Finset v642603) z₂
  have hVc : w931289 V z₂ 0 := w469701 hV
  obtain ⟨y, hy, w176903⟩ := hlift V hVc
  have w046396 := w666226 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : v987712 (fun v α => v (.inl α) + u * v (.inr α)) V = v987712 (w063006 u) V := rfl
  rw [happ] at w046396
  obtain ⟨g, hg⟩ := w072029 _ Z z _ 0 w046396 w512847
  have hoff : w932892 (w060389 g (v987712 (w063006 u) V)) Z L.π := by
    unfold w932892 at hg ⊢
    linarith
  have w887369 : L.S.w889322 V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (w475736 V z₂ L.x hVc).1 L.S w112801.w641148 P hP
    exact ⟨E, w875376 _ V E _ _ hE w949001⟩
  have hrep : L.S.w710721 V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (w411657 L.S).mono w176903 le_rfl fun P hP hq => ?_
    exact (w929565 L.S P V _ a y _ _ hP hq).w305471 y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.w987722.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', w207418⟩ :=
    finish L hL V Z (w063006 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep w887369 (fun α => hVc.1 α) hoff (w302629 u w)
    (by have := w112801.card; rw [Fintype.card_sum] at this; omega) w112801.sum
  refine ⟨y', hy', (w411657 L.S).mono w207418 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (w929565 L.S P Z _ a y' _ _ hP hq).w305471 y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end w439130.w906888.w682013.v992012

end

end

noncomputable section
namespace w439130.w906888.w682013.v992012
open NumberField Module w439130.v896959

variable {F : Type} [Field F] [NumberField F]

private theorem w530929 : 0 ≤ w836812 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem w993316 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ w848556 F := by
  have := w530929 (F := F)
  unfold w848556
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem w219515 : 0 ≤ w848556 F :=
  le_trans (by positivity) (w993316 (F := F))

private theorem w381760 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem w842794 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem w036816 : w168457 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [w168457, h]

private theorem w526611 : w168457 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [w168457, h]

private theorem w763970 (x : 𝓞 F) : house (x : F) ≤ Real.exp (w168457 x) := by
  rw [w168457, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem w653083 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : w826149 F ω)
    (j : Fin (finrank ℚ F)) : w168457 (ω j) ≤ w848556 F := by
  have hS : 1 ≤ w423536 F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp w530929
  calc w168457 (ω j) ≤ Real.log (w423536 F * Real.exp (w836812 F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.w671160 j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, w423536, Real.log_exp]
    _ ≤ w848556 F := by
        unfold w848556
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem w378948 : w883987 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have w579870 : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := w842794 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), w381760 _ w579870, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact w036816.trans_le w219515
      | some j => exact w653083 hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, w526611]
      exact w219515
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (w848556 F + w168457 x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : w423536 F ≤ Real.exp (w848556 F) :=
            Real.exp_le_exp.2 w993316
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ w423536 F * house (x : F) := hω.w721637 x j
            _ ≤ Real.exp (w848556 F) * Real.exp (w168457 x) :=
              mul_le_mul hS (w763970 x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (w848556 F + w168457 x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end w439130.w906888.w682013.v992012

end
