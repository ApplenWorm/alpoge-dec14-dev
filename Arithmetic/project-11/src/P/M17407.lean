import P.M18780

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130 w735441

private theorem w019377 (w570170 : w722405) {N q : ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (w201609 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : v129527 K fun _ : Fin N => w401937 N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ w548977 p _ K 1 γ ∧ γ ≤
        w658495 N q d t ∧ ∀ f i,
      ev K _ (w258180 p K (w401937 N q t) N (w201609 f)) P₀ ∈ w360719 p _ K (w502878 {i})
          ((w852908 N q t + 1) * w757562 N q d t) := by
  have w404670 : (0 : ℝ) ≤ w757562 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ w401937 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ w362988 N q t := Nat.cast_nonneg _
  have w737332 : (4 * w401937 N q t + 4) * (w401937 N q t + 1) * (w362988 N q t + 1) ≤ w757562 N q d t := by
    unfold w757562; omega
  have hTm : ((4 * w401937 N q t + 4) * (w401937 N q t + 1) * (w362988 N q t + 1) : ℝ) ≤ w757562 N q d t := by
    exact_mod_cast w737332
  have hb : 8 * (q + 1) * N ≤ 2 ^ w051587 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ w982458 N t := by unfold w982458; nlinarith
  have hm : w401937 N q t + 1 = w982458 N t ^ 2 * (2 * w051587 N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold w051587; omega))
  have w978978 : (16 : ℝ) ≤ w982458 N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / w982458 N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have w308160 : (0 : ℝ) ≤ w852908 N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (w401937 N q t + 1) * (1 - 1 / w982458 N t) * θ =
      (w852908 N q t + 1) * w757562 N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have w840813 : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ w362988 N q t := by
      have : 48 * N ≤ w362988 N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ w362988 N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (w401937 N q t + 1 : ℝ) * (1 - 1 / w982458 N t) by positivity)
    calc _ ≤ (w401937 N q t + 1 : ℝ) * 1 * ((4 * w401937 N q t + 4) * (w362988 N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg w308160 w404670, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := w570170 p K N q (w051587 N q) (w982458 N t) (w401937 N q t) θ w201609
      (by omega) hb hX hm w840813
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ w786239 N q := by unfold w786239 w530183; omega
  have key : (w852908 N q t + 1) * (w982458 N t + 2) + (w852908 N q t + w786239 N q) ≤
      (w852908 N q t + w786239 N q) * w982458 N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [w852908, w982458, mul_assoc 64, mul_right_comm _ (w786239 N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (w786239 N q) y2, hs]
  have w415429 : ((w852908 N q t : ℝ) + 1) * (1 + 2 / w982458 N t) ≤
      (1 - 1 / w982458 N t) * (w852908 N q t + w786239 N q) := by
    have : ((w852908 N q t : ℝ) + 1) * (w982458 N t + 2) + (w852908 N q t + w786239 N q) ≤
        (w852908 N q t + w786239 N q) * w982458 N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < w982458 N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / w982458 N t) * ((w401937 N q t + 1) * (1 - 1 / w982458 N t) * θ) := by ring
    _ = N * w757562 N q d t * ((w852908 N q t + 1) * (1 + 2 / w982458 N t)) := by rw [hθ]; ring
    _ ≤ N * w757562 N q d t * ((1 - 1 / w982458 N t) * (w852908 N q t + w786239 N q)) :=
        mul_le_mul_of_nonneg_left w415429 (by positivity)
    _ = _ := by simp only [w658495]; push_cast; ring

theorem w722422 : w923074 := by
  intro w570170 w667821 w184031 w528978 w885552 w277716 hDiv
  intro N q d t u hN hd p _ hp R _ σ B w546357 M M₀ w403562 j₁ j₂ w610183 hj hM w140021 w557112 c h' hc hh'
  classical
  obtain ⟨n1, w570428, w074350, w809400, w748021, w962180, w676633⟩ := w883853 (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have w404670 : (0 : ℝ) ≤ w757562 N q d t := Nat.cast_nonneg _
  have w737332 : (4 * w401937 N q t + 4) * (w401937 N q t + 1) * (w362988 N q t + 1) ≤ w757562 N q d t := by
    unfold w757562; omega
  have w216720 : (4 * w401937 N q t + 4 : ℝ) ≤ w757562 N q d t := by
    have h1 : 4 * w401937 N q t + 4 ≤ (4 * w401937 N q t + 4) * ((w401937 N q t + 1) * (w362988 N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans w737332
  choose P0 γ w995351 w556994 hds w966228 using fun i : Fin d =>
    w019377 w570170 d t hN p (w080701.w702044 p) (w634090 p N q d σ B i)
  have w923469 : ∀ I : v174850 fun _ : Fin N => w401937 N q t + 1, 0 ≤ v957260 p 1 I :=
    fun I => w073840 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : v174850 fun _ : Fin N => w401937 N q t + 1), v957260 p 1 I ≤
      4 * (w401937 N q t : ℝ) + 3 → ∀ j,
      ev (w080701.w702044 p) (fun _ : Fin N => w401937 N q t + 1)
          (w258180 p (w080701.w702044 p) (w401937 N q t) N (w634090 p N q d σ B i f))
          (D p (w080701.w702044 p) I (P0 i)) ∈ w360719 p (fun _ : Fin N => w401937 N q t + 1) (w080701.w702044 p)
              (w502878 {j})
        (w852908 N q t * w757562 N q d t + 1) := by
    intro i f I hI j
    exact w304428 (w184031 p (w080701.w702044 p) N _ _ (P0 i) _ _ (w636050 σ B i f (w557112 i f))
        (w966228 i f) I hI j) (by linarith)
  have w313408 : ∀ i (I : v174850 fun _ : Fin N => w401937 N q t + 1)
      (a : Fin (N - 1) → WittVector p (w080701.w702044 p)),
      v957260 p 1 I ≤ 4 * (w401937 N q t : ℝ) + 3 →
      (∃ R' : v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1,
          R' ∈ w271546 p _ _ 1 (w857090 N q d t) ∧
        R' ∈ w271546 p _ _ (fun x => w414595 N q d t c h' x.1) (w345651 N q d t u h' 0 / d) ∧
        w600782 p N q d t (w401937 N q t + 1) i a (D p (w080701.w702044 p) I (P0 i)) - R' ∈ w783971 p
            (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) * w271546 p _ _ 1 (w857090 N q d t)) ∧
      w600782 p N q d t (w401937 N q t + 1) i a (D p (w080701.w702044 p) I (P0 i)) ∈
        (Submodule.span (w080701.w702044 p) {w199037 p _ (w080701.w702044 p) (X (w295913.v054334, i)) ^ w757562 N q d t} ⊔
            w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))) * w271546 p _ _ 1 (w857090 N q d t) ∧
      w600782 p N q d t (w401937 N q t + 1) i a (D p (w080701.w702044 p) I (P0 i)) ∈
        w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
                (w757562 N q d t + (w658495 N q d t : ℝ)) := by
    intro i I a hI
    have w214820 := w168005 I (w556994 i)
    have hγ' : γ i - v957260 p 1 I ≤ w658495 N q d t := by linarith [hds i, w923469 I]
    exact ⟨w277716 N q d t u hN hd p hp R σ B w546357 M M₀ w403562 j₁ j₂ w557112 c h' hc hh' i a _ _ w214820 hγ'
        (fun f j => w304428 (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv w667821 w184031 N q d t u hN hd p hp R σ B w546357 M M₀ w403562 j₁ j₂ hM w557112 i a _ _ w214820 hγ'
        (fun f j => hframe i f I hI j),
      w333856 (w723092 i a w214820) (by linarith [w923469 I])⟩
  choose R' hR1 w043364 w870891 using fun i I a hI => (w313408 i I a hI).1
  have w215903 : (d : ℝ) * w857090 N q d t ≤ w040448 N q d t u := by exact_mod_cast n1
  have w396551 : (d : ℝ) * (w757562 N q d t + w857090 N q d t) ≤ w040448 N q d t u := by exact_mod_cast w570428
  have w424931 : ∀ ch : Fin d → (v174850 (fun _ : Fin N => w401937 N q t + 1) ×
      (Fin (N - 1) → WittVector p (w080701.w702044 p))),
      (∀ i, v957260 p 1 (ch i).1 ≤ 4 * (w401937 N q t : ℝ) + 3) →
      ∏ i, w600782 p N q d t (w401937 N q t + 1) i (ch i).2 (D p (w080701.w702044 p) (ch i).1 (P0 i)) ∈
        (w556826 p N q d σ (w401937 N q t + 1) (w040448 N q d t u) (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂)
          (w414595 N q d t c h') (w345651 N q d t u h') (w055593 N q d t u) 1 ⊔ w783971 p (w080701.w702044 p)
              (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))) * w271546 p
          (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
              (d * (w757562 N q d t + (w658495 N q d t : ℝ) + w857090 N q d t)) := by
    intro ch hch
    exact w877868 hd σ B w546357 M M₀ w403562 j₁ j₂ c h' (Nat.cast_nonneg _) w215903 w396551 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => w043364 _ _ _ _)
      (fun i => w870891 _ _ _ _) (fun i => (w313408 i _ _ (hch i)).2.1)
          (fun i => (w313408 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((w295913.y x.1 x.2 : w295913 N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [w295913.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, w036682⟩ := w526080 (p := p)
      (dep := (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) (K := (w080701.w702044 p))
          (w556826 p N q d σ (w401937 N q t + 1) (w040448 N q d t u) (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂)
          (w414595 N q d t c h') (w345651 N q d t u h') (w055593 N q d t u) 1 ⊔ w783971 p (w080701.w702044 p)
              (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)))
    (fun ch : v174850 (fun _ : Fin N => w401937 N q t + 1) × (Fin (N - 1) → WittVector p (w080701.w702044 p)) =>
      v957260 p 1 ch.1 ≤ 4 * (w401937 N q t : ℝ) + 3)
    (fun i => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        (X (w295913.v034202, i)) ^ w757562 N q d t)
    (fun i ch => ev (w080701.w702044 p) (fun _ : Fin N => w401937 N q t + 1)
        (w946235 p N q d (w401937 N q t + 1) i ch.2)
      (D p (w080701.w702044 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ w844545 N q d t})
    (fun i h => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
            w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] h))
    (δ₀ := d * (w757562 N q d t + (w658495 N q d t : ℝ) + w857090 N q d t))
        (b := w189719 N (w401937 N q t) (w658495 N q d t))
    (fun ch hch => w424931 ch hch)
        ⟨(0, 0), by
            simp only [v957260, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i w768082 hNN => by
      obtain ⟨hb, w375397, w156631, w514821, w445363, w367314⟩ :=
          w528978 p (w080701.w702044 p) (w295913 N q d × Fin d) N (w401937 N q t)
        (w658495 N q d t) (fun b j => ((w295913.y b j : w295913 N q d), i)) hN (hinj i)
        (lt_of_le_of_lt w748021 hp) (P0 i) (γ i) (w995351 i) (w556994 i) (hds i) w768082
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨w156631, w375397, w514821, w445363⟩, w367314⟩)
  choose δ w797538 w649866 using fun i => (hG i).2
  refine ⟨fun i => w051846 (w403562 : (w080701.w702044 p)) (h i), δ,
    fun i => ⟨w793945 _ (hG i).1, w376092 _ (w797538 i), w649866 i⟩, ?_⟩
  have key := w829986 hN σ B w546357 M M₀ w403562 j₁ j₂ c h' w885552 w676633 h δ w797538 w649866 w036682
  refine w500730 _ key ?_
  have hn3 : ((d * (w757562 N q d t + w658495 N q d t + w857090 N q d t) + d * w189719 N (w401937 N q t)
      (w658495 N q d t) +
      d * w844545 N q d t : ℕ) : ℝ) ≤ w481135 N q d t u := by exact_mod_cast w074350
  have w520164 : ((d * ((N + 1) * w844545 N q d t) + d * (w757562 N q d t + w844545 N q d t) : ℕ) : ℝ) ≤
      w481135 N q d t u := by
    exact_mod_cast w809400
  push_cast at hn3 w520164
  exact max_le (by linarith) (by linarith)

end w403962.w560503.w338905
