module

public import P.M65327
public import P.M23067
public import P.M59365
public import P.M10658
public import P.M11926
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private theorem w936802 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem w643939 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem w801520 {x S₁ w480636 : ℝ} (hx : 1 ≤ x) (hxS : x ≤ S₁) (hS₁ : 10 ^ 9 ≤ S₁)
    (hδ : 1 / S₁ ≤ w480636) :
    20 * √x * (1 + Real.log (√x / w480636)) + 2 ≤ 100 * √x * Real.log S₁ ∧
      100 * √x * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hδ
  have w643367 : 3 ≤ Real.log S₁ := w936802 hS₁
  set L := Real.log S₁ with hL
  set t := √x with ht
  have w038255 : 1 ≤ t := by rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have w846707 : 0 < t := by linarith
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hxS
  have w270896 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log w846707 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / w480636 ≤ S₁ := by
    rw [div_le_iff₀ w522544]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (t / w480636) ≤ 1 + 1.5 * L := by
    have h1 : t / w480636 ≤ t * S₁ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv w846707.le
    have h2 : Real.log (t / w480636) ≤ Real.log (t * S₁) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul w846707.ne' hS0.ne'] at h2
    linarith
  refine ⟨?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 20 * t)
    have : 0 ≤ t * (L - 3) := mul_nonneg w846707.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have w161208 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have w225177 : Real.log u ≤ 10.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := w643939
      linarith
    have w262360 : 0 ≤ L := by linarith
    have e1 : 100 * t * L ≤ 100 * u * L := by
      have := mul_le_mul_of_nonneg_right htu w262360
      nlinarith
    have e2 : 100 * u * L ≤ 200 * u * (10.4 + u / 31622) := by
      rw [w161208]; have := mul_le_mul_of_nonneg_left w225177 (by positivity : (0 : ℝ) ≤ 200 * u)
      nlinarith
    have w694113 : 200 * u * (10.4 + u / 31622) ≤ u ^ 2 / 2 := by
      have : 0 ≤ u * (u - 31622) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [← hu]; linarith

private theorem w157162 {sc : w816080} (hT : 1 ≤ sc.T) {k : ℕ} (hk : k ≤ 5) : w648824.v670591 sc k ≤ o₁ sc := by
  unfold o₁ w648824.v670591
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem w581474 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η P q' (D + 2 * S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * w480636) (ε + o₁ sc),
        s'.y = v243971 1 q' s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 q' _ hT _ hS hP w100591 hz w922698 hcz hr hR
    w569872 hD w908310 hlo _ w015004 w985840 w379563 hcard0 s
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : 0 < sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w568529 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard0
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) w922698) hcz
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have w693152 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have w142431 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w908310 α]
  have w402867 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ w857782
    have := w985840 α
    nlinarith [w693152 α]
  have w539763 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [w693152 α]) (w402867 α)).trans (w142431 α)
  choose ζ' hζ' using fun α => (hS (P α) (hP α)).2 (q' α) (w379563 α) (w539763 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have w646646 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (w094685 α)) (by linarith))
  have hMU : ∀ α, M α + 1 ≤ U + 30 * Real.log sc.T := fun α => by
    have w053758 : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le w404670]
      have := Real.exp_one_lt_d9
      have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have w747106 : (10 : ℝ) ≤ sc.T := w754179.trans hT.1
      linarith
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [w908310 α]
    · rw [max_eq_left hle]; push_cast at hlo; linarith
  obtain ⟨w553413, hQf⟩ : ∃ w553413 : σ → ℕ, ∀ α, w553413 α = ⌈Real.exp (M α)⌉₊ := ⟨_, fun _ => rfl⟩
  have w332728 : ∀ α, 0 < w553413 α := fun α => by rw [hQf]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have : ∀ α, NeZero (w553413 α) := fun α => ⟨(w332728 α).ne'⟩
  have w170599 : ∀ α, Real.exp (M α) ≤ w553413 α := fun α => by rw [hQf]; exact Nat.le_ceil _
  have w653440 : ∀ α, M α ≤ Real.log (w553413 α) := fun α => by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast w332728 α)]; exact w170599 α
  have w927484 : ∀ α, Real.log (w553413 α) ≤ M α + 1 := fun α => by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast w332728 α), Real.exp_add]
    have h1 : 1 ≤ Real.exp (M α) := Real.one_le_exp (w646646 α)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : ((w553413 α : ℕ) : ℝ) < Real.exp (M α) + 1 := by
      rw [hQf]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith
  have w957931 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log w404670]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ w553413 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [w094685 α]), w957931]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ w553413 α := w170599 α
  have w328297 : ∀ α, lo ≤ Real.log (w553413 α) := fun α =>
    le_trans (by rw [hM]; exact le_max_left _ _) (w653440 α)
  have w109546 : ∀ α, Real.log (w553413 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [w927484 α, hMU α]
  have J : ∀ α, w.w514595 sc (w553413 α) ((P α).w321324 h η) := fun α =>
    ((hS (P α) (hP α)).1 (w553413 α) (w328297 α) (w109546 α)).some
  have hcell := w648824.w852907 (a := fun α => (P α).w321324 h η) (Q := w553413) w985840 hQ
    (fun α => (w109546 α).trans w015004) hT hcard J s.good hζ'
  have w807230 : 0 < S₁ := by linarith [hr.w890057]
  have w752668 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  obtain ⟨hb1, hb2⟩ := w801520 w752668 w569872 hr.w890057 hr.w458423
  set s0 := √((Fintype.card σ : ℝ) * z) with hs0
  have w411156 : 1 ≤ s0 := by rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt w752668
  have w017561 : s0 ≤ S₁ := by
    rw [hs0]
    calc √((Fintype.card σ : ℝ) * z) ≤ √(S₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.w890057])
      _ = S₁ := Real.sqrt_sq w807230.le
  have hH : Real.log (∏ α, (q α : ℝ)) ≤ s0 ^ 2 := by
    rw [hs0, Real.sq_sqrt (by positivity), Real.log_prod (fun α _ => by linarith [w094685 α])]
    calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      _ = (Fintype.card σ : ℝ) * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by linarith [hr.w414919]
  have hD' : D ≤ S / 10 ^ 9 := hD.trans (div_le_div_of_nonneg_left hS0 (by norm_num) (by norm_num))
  have w775088 := v477383.w662533 hr 1 (by push_cast; linarith [hr.w890057]) q' w411156 w017561 hH
    (by linarith) (by push_cast; linarith) hD' s.rat
  refine ⟨⟨ζ', hζ', v243971 1 q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · refine v477383.w975957 w775088 (by push_cast; linarith) le_rfl (by push_cast; linarith)
  · intro X hX
    have a1 := w623087.v243971 1 q' s.w305471 X hX
    have a2 := hcell X hX
    have he : w648824.v670591 sc 2 ≤ o₁ sc := w157162 w857782 (by norm_num)
    have w694113 := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    calc dist ((v243971 1 q' s.y).Y X) ((w889322.v361912 fun α => (ζ' α).tow889322).Y X)
        ≤ dist ((v243971 1 q' s.y).Y X) ((v243971 1 q' (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X) +
          dist ((v243971 1 q' (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X)
            ((w889322.v361912 fun α => (ζ' α).tow889322).Y X) := dist_triangle _ _ _
      _ ≤ (ε + o₁ sc) * √(Fintype.card σ) := by linarith
  · intro δ hab
    have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
        (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
        ∀ α, Nonempty (w.w514595 sc (Q α) (w858600 h η P α)) := fun Q _ _ w669174 α =>
      (hS (P α) (hP α)).1 (Q α) (w669174 α).1 (w669174 α).2
    have := w648824.w584892 hT hcard w015004 w985840 w908310 s.y hex hab
    exact w004620 le_rfl (by linarith [w157162 (sc := sc) w857782 (k := 2) (by norm_num)]) this

end w920300.w502244
