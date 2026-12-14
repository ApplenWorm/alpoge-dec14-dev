module
public import P.M48034
public import P.M92465
public import P.M74848
public import P.M78373
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w449705 {M d : ℕ} {G F : w034115 g} (hG : G ∈ w666587 g M)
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

private theorem w670717 {M d : ℕ} {G : w034115 g} (hG : G ∈ w070339 g M)
    (hd : w912376 d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : w144373 g,
      w149763 c (w144437 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := w696392 hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, w007372, w922698⟩ := w959643 hy.1 1
  have h1 := hC z (w007372 ▸ hy)
  rw [hf z, w922698, w007372, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (w144437 y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem w536264 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∀ (d : ℕ) (F : w034115 g), F ∈ w666587 g M → w912376 d F →
      ∃ C : ℝ, ∀ x : w144373 g, ‖F.1 x‖ ≤ C * ‖fun a => (w252331 M a).1 x‖ ^ d := by
  have hc := hL.w219980
  have hM := hL.v585129
  have hA := hL.w054646
  intro d F hF w995398
  set c₀ : ℝ := 1 / 2 with w697497
  have hc₀ : 0 < c₀ := by norm_num [w697497]
  obtain ⟨S, hSR, hS⟩ := w995457 hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (w912376 d G → ∀ y : w144373 g,
      w149763 c (w144437 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : w912376 d G
    · obtain ⟨K, hK0, hK⟩ :=
        w670717 (w666302 g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have w022392 : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.w592122 le_rfl (w144437 x.1) x.2
  obtain ⟨G, w707638, w927910⟩ := hS Γ
  have w779249 := w449705 (hSR G w707638) Γ w927910 w995398
  let x' : w144373 g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : w144437 x'.1 = Γ.act (w144437 x.1) := Γ.w987717 x
  have w644548 : F.1 x = G.1 x' := by
    rw [← w927910]
    rfl
  have hb := hK G w707638 w779249 x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := w550369 hM hA _ hΓ
  have hn : ‖fun a => (w252331 M a).1 x'‖ = ‖fun a => (w252331 M a).1 x‖ := Γ.w145867 x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (w252331 M a).1 x‖ := by
    have h1 : ‖(w252331 M a).1 x'‖ ≤ ‖fun a => (w252331 M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (w252331 M a).1 x') a
    rw [w025360, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖w667951 M (Γ.act (w144437 x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G w707638 ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, w707638⟩)
  rw [w644548]
  calc ‖G.1 x'‖ ≤ K G w707638 * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (w252331 M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem w456897 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : w034115 g), F ∈ w666587 g M → w912376 d F →
      ∃ C : ℝ, ∀ x : w144373 g, ‖F.1 x‖ ≤ C * ‖fun a => (w252331 M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M w432643 hM h4 => w536264 (w140021 M w432643 hM h4)⟩

end w439130.w611278
