module
public import P.M75633
public import P.M74848
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w260797 {M d : ℕ} {G F : w034115 g} (hG : G ∈ w666587 g M)
    (Γ : w398124 g M) (hΓ : Γ.v576004 G = F) (hF : w912376 d F) : w912376 d G := by
  obtain ⟨D, H, hH, rfl⟩ := w047631 g M G hG
  set H' : ℕ → w034115 g := fun e => if e < D then H e else 0 with w837062
  have w491155 : ∀ e, w912376 e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [w837062, he] using (hH e).2
    · simpa [w837062, he] using w583883 (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [w837062, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [w837062, Finset.mem_range.1 he]
  set K : ℕ → w034115 g := fun e => Γ.v576004 (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, w912376 e (K e) := fun e => by
    refine (Γ.w596450 (w491155 e)).add (w912376.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact w583883 e
  have w818227 : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := w521681 hKf w818227
  rw [hsum, Finset.sum_eq_single d]
  · exact w491155 d
  · intro e he hed
    apply Γ.w811714
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem w796997 {M d : ℕ} {G : w034115 g} (hG : G ∈ w104117 g M d) :
    w912376 d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact w583883 d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem w691833 {M d : ℕ}
    (hb : ∀ F : w034115 g, F ∈ w666587 g M → w912376 d F →
      ∃ C : ℝ, ∀ x : w144373 g, ‖F.1 x‖ ≤ C * ‖fun a => (w252331 M a).1 x‖ ^ d)
    {G : w034115 g} (hG : G ∈ w104117 g M d) :
    ∃ C : ℝ, ∀ x : w144373 g, ‖G.1 x‖ ≤ C * ‖fun a => (w252331 M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : w034115 g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem w001446 {M d : ℕ} {F : w034115 g}
    (hF : F ∈ w104117 g M d) : ∃ T : Finset (w034115 g), (∀ G ∈ T, G ∈ w104117 g M d) ∧
      ∀ Γ : w398124 g M, ∃ G ∈ T, Γ.v576004 G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (w034115 g), (∀ G ∈ S, G ∈ w104117 g M d) ∧
      ∀ Γ : w398124 g M, ∃ G ∈ S, Γ.v576004 G = (P i).1 := by
    intro i
    obtain ⟨hPR, w513159⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := w995457 hPR
    refine ⟨S.filter fun G => w912376 d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨w707638, w779249⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G w707638, w779249⟩
    · obtain ⟨G, w707638, w927910⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨w707638, w260797 (hSR G w707638) Γ w927910 w513159⟩, w927910⟩
  choose S w437621 hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w437621 i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G w707638 w927910 using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 w707638, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, w927910]

theorem w476117 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∀ (d : ℕ) (F : w034115 g), F ∈ w104117 g M d → F ≠ 0 →
      ∃ (Γ : w398124 g M) (G : w034115 g) (x₀ : w144373 g) (S : ℝ),
        G ∈ w104117 g M d ∧ Γ.v576004 G = F ∧ x₀.1 none = 1 ∧ w149763 c (w144437 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (w252331 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : w144373 g, ‖G.1 y‖ ≤ S * ‖fun a => (w252331 M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have w418967 : w669896 g M c := hL.w592122 le_rfl
  have hden : ∀ x : w144373 g, 0 ≤ ‖fun a => (w252331 M a).1 x‖ ^ d := fun x => by positivity
  have w502249 : ∀ G ∈ w104117 g M d, BddAbove (Set.range fun x : w144373 g =>
      ‖G.1 x‖ / ‖fun a => (w252331 M a).1 x‖ ^ d) ∧ ∀ x : w144373 g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (w252331 M a).1 x‖ ^ d * ‖fun a => (w252331 M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := w691833 (w536264 hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : w034115 g → ℝ := fun G => ⨆ x : w144373 g, ‖G.1 x‖ / ‖fun a => (w252331 M a).1 x‖ ^ d
  have hs : ∀ G ∈ w104117 g M d, ∀ x : w144373 g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (w252331 M a).1 x‖ ^ d :=
    fun G hG x => ((w502249 G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (w502249 G hG).1 x) (hden x))
  obtain ⟨T, w286841, hT⟩ := w001446 hF
  set T' := T.filter fun G => ∃ Γ : w398124 g M, Γ.v576004 G = F with hT'
  have hmem : ∀ (Γ : w398124 g M) (G : w034115 g), G ∈ T → Γ.v576004 G = F → G ∈ T' :=
    fun Γ G hG w927910 => Finset.mem_filter.2 ⟨hG, Γ, w927910⟩
  obtain ⟨t, ht⟩ := w208607 (g := g)
  let x₁ : w144373 g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (w144373 g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := w418967 (w144437 x₁.1) x₁.2
  obtain ⟨G₀, w945533, w812357⟩ := hT Γ₀
  have w713276 : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ w945533 w812357⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' w713276 s
  set S := T'.sup' w713276 s with w677583
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : w144373 g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← w812357, h0, map_zero]
  have w871604 : 0 < S := by
    have w477813 := w286841 G₀ w945533
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have w579870 : 0 < ‖fun a => (w252331 M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(w502249 G₀ w477813).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (w252331 M a).1 y₀‖ ^ d := div_pos hpos w579870
      _ ≤ s G₀ := le_ciSup (w502249 G₀ w477813).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ w945533 w812357)
  obtain ⟨y, hy⟩ : ∃ y : w144373 g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (w252331 M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self w871604)
  obtain ⟨Γ₁, w517565⟩ := (Finset.mem_filter.1 hG₁).2
  have w544927 := w286841 G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (w252331 M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((w502249 G₁ w544927).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', w994983⟩ := w418967 (w144437 y.1) y.2
  obtain ⟨G, w232560, w927910⟩ := hT (Γ'.v789796 Γ₁)
  have w301506 : Γ'.v576004 G = G₁ :=
    Γ₁.w811714 (by rw [← w398124.w984969, w927910, w517565])
  have w391614 := w286841 G w232560
  obtain ⟨f, hf⟩ := w796997 w391614
  let y' : w144373 g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have w808631 : w144437 y'.1 = Γ'.act (w144437 y.1) := Γ'.w987717 y
  obtain ⟨x₀, w705225, w662807⟩ := w959643 (τ := w144437 y'.1) y'.2 1
  have w312585 : G.1 y' = G₁.1 y := by
    rw [← w301506]
    rfl
  have hθ : (fun a => (w252331 M a).1 y') = y'.1 none • fun a => (w252331 M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, w025360, w025360, w705225, w662807, one_mul]
  have w784601 : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, w705225, w662807, one_pow, one_mul]
  have w860779 : y'.1 none ^ d * G.1 x₀ ≠ 0 := w784601 ▸ w312585 ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul w860779)
  have h1 : S / 2 * ‖fun a => (w252331 M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [w312585, show ‖fun a => (w252331 M a).1 y'‖ = ‖fun a => (w252331 M a).1 y‖ from
      Γ'.w145867 y]
    exact hy2
  refine ⟨Γ'.v789796 Γ₁, G, x₀, S, w391614, w927910, w662807, ?_, right_ne_zero_of_mul w860779, ?_, fun z => ?_⟩
  · rw [w705225, w808631]
    exact w994983
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (w252331 M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (w252331 M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [w784601, norm_mul, norm_pow]
  · exact (hs G w391614 z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G w232560 w927910)) (hden z))

theorem w784943 (h : w005582) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : w034115 g), F ∈ w104117 g M d → F ≠ 0 →
      ∃ (Γ : w398124 g M) (G : w034115 g) (x₀ : w144373 g) (S : ℝ),
        G ∈ w104117 g M d ∧ Γ.v576004 G = F ∧ x₀.1 none = 1 ∧ w149763 c (w144437 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (w252331 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : w144373 g, ‖G.1 y‖ ≤ S * ‖fun a => (w252331 M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := w254651 h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).w219980
  exact ⟨c, M₀, hc, fun M w432643 hM h4 => w476117 (hL M w432643 hM h4)⟩

end w439130.w611278
