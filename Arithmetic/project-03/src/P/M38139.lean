import P.M16422
import P.M43685

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

def w560042 (a b c g κ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a' : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a' u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      w612299 β Q = 6 → ¬w940569 7 β Q → ¬w389237 β Q → ¬w643925 β Q →
        ∃ (l z : ℂ) (A B C g₀ : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / ((a k H : ℝ) + 1) ≤ A ∧
          A ≤ b k H ∧ |B| ≤ b k H ∧ |C| ≤ c k H ∧
          (∀ q : ℕ, 0 < q → 1 / ((κ k H : ℝ) + 1) ^ q ≤ ‖l ^ q - 1‖) ∧
          (∀ m : ℕ, l ^ m ≠ z → 1 / ((κ k H : ℝ) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖) ∧
          (1 / ((g k H : ℝ) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) ∧
          ∀ (x : ℝ) (m : ℕ), w035868 β Q x m = w966123 β ^ m *
            ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀)

def w546337 : Prop :=
  ∃ a b c g κ : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧ Computable₂ g ∧
    Computable₂ κ ∧ w560042 a b c g κ

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem w223924 {α : Type} [Primcodable α] {M a b c g κ : α → ℕ}
    (hM : Computable M) (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (hg : Computable g) (hκ : Computable κ) :
    Computable fun x => w034952 (M x) (a x) (b x) (c x) (g x) (κ x) := by
  have add := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_add.to_comp.comp hf hf' : Computable fun x => f x + f' x)
  have mul := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_mul.to_comp.comp hf hf' : Computable fun x => f x * f' x)
  have pow := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (w043436.to_comp.comp hf hf' : Computable fun x => f x ^ f' x)
  have w220534 := fun n : ℕ => (Computable.const n : Computable fun _ : α => n)
  unfold w034952
  exact mul (w220534 16) (pow hκ (add (add (add (add hM (mul hg (add (mul (w220534 72) hb)
    (mul (w220534 32) hc)))) (mul (w220534 16) (pow hκ hM))) (mul (mul (w220534 18) ha) hc)) (w220534 24)))

theorem w143782 {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : ∀ i, β i ≠ 0) (hD : w612299 β Q = 6) : 0 < s ∧ 0 < w966123 β := by
  obtain ⟨i, hi⟩ : (w141269 β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    simp [w612299, h] at hD
  refine ⟨Fin.pos i, ?_⟩
  have : ‖β i‖ = w966123 β := (Finset.mem_filter.mp hi).2
  rw [← this]
  exact norm_pos_iff.mpr (hβ i)

theorem w791893 (w962825 : w276568) (w450852 : w120272)
    (w686411 : w546337) : w915430 := by
  obtain ⟨w645653, w790653, hS⟩ := w962825
  obtain ⟨w098477, W, w188591, hW, hL⟩ := w450852
  obtain ⟨a, b, c, g, κ, ha, hb, hc, hg, hκ, hP⟩ := w686411
  refine ⟨fun p => max (max p.1 (w098477 p.2.1 p.2.2) + W p.2.1 p.2.2)
    (w034952 (max p.1 (w645653 p.2.1 p.2.2)) (a p.2.1 p.2.2 + 1) (b p.2.1 p.2.2)
      (c p.2.1 p.2.2) (g p.2.1 p.2.2 + 1) (κ p.2.1 p.2.2 + 1)), ?_, ?_⟩
  · have hN : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have hk : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have two := fun {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) =>
      (hf.comp hk hH : Computable fun p : ℕ × ℕ × ℕ => f p.2.1 p.2.2)
    have succ := fun {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) =>
      (Primrec.nat_add.to_comp.comp hf (Computable.const 1) :
        Computable fun p : ℕ × ℕ × ℕ => f p + 1)
    have w382937 := fun {f f' : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hf' : Computable f') =>
      (Primrec.nat_max.to_comp.comp hf hf' : Computable fun p => max (f p) (f' p))
    exact w382937 (Primrec.nat_add.to_comp.comp (w382937 hN (two w188591)) (two hW))
      (w223924 (w382937 hN (two w790653)) (succ (two ha)) (two hb) (two hc)
        (succ (two hg)) (succ (two hκ)))
  · intro N k H a' u hu r hr s β Q hf hD w854758 hstab
    by_cases w944301 : w643925 β Q
    · obtain ⟨m, hm1, w304552, hneg⟩ := hL k H a' u hu r hr s β Q hf w944301
        (max N (w098477 k H)) (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, le_trans w304552.le (le_max_left _ _), hneg⟩
    obtain ⟨hs, hρ⟩ := w143782 hf.2.1 hD
    obtain ⟨l, z, A, B, C, g₀, hl, hz, hA, w914168, w287275, hC, w239942, w475613, w869464, hV⟩ :=
      hP k H a' u hu r hr s β Q hf hD w854758 hstab w944301
    have w555610 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := fun n => by push_cast; ring
    obtain ⟨m, hm1, w304552, hneg⟩ := w524918 (a := a k H + 1) (g := g k H + 1)
      (κ := κ k H + 1) hl hz (Nat.succ_pos _) (by rw [w555610]; exact hA) w914168 w287275 hC (by omega)
      (by rw [w555610]; exact w239942) (by rw [w555610]; exact w475613)
      (w869464.imp (fun h => ⟨Nat.succ_pos _, by rw [w555610]; exact h⟩) id) (max N (w645653 k H))
    refine ⟨m, le_trans (le_max_left _ _) hm1, le_trans w304552 (le_max_right _ _), ?_⟩
    have w520115 : w035868 β Q m m < 0 := by
      rw [hV]
      exact mul_neg_of_pos_of_neg (pow_pos hρ m) hneg
    have hpos := hS k H a' u hu r hr s β Q hf hs m (le_trans (le_max_right _ _) hm1)
    have : (u (w558593 k * m + r) : ℝ) < 0 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) w520115.le
      linarith
    exact_mod_cast this

end w439130.v447140.v204334
