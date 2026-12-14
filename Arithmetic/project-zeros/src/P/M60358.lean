module

public import P.M09698
public import P.M67785
public import P.M74690
public import P.M19716
public import P.M30961
public import P.M17463
public import P.M17991

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w065548.w653701

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v193216.w774468

theorem w226161 {w : w883580.w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ w846851 : w889322 w Γ} {y w281531 : w889322 w Δ} {δ : ℝ} (h : Le act w846851 w281531 δ) (h₁ : w623087 ξ w846851 0) (h₂ : w623087 y w281531 0) :
    Le act ξ y δ := by
  have h₁' : w623087 w846851 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : w623087 w281531 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := w958393 (w257263 h h₁') h₂'
  simpa using this

theorem w346124 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ) (C : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ∀ v : v617641,
      Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (v211162 (w := w) m v (w877402 𝓔 N)) (w889322.w780036 (m : ℝ≥0)) (w648824.v670591 sc 5) := by
  refine ⟨3000, fun c hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 C hS 𝓔 _ w223642 _ _ N₁ _ hN₁ v => ?_⟩
  have hT := hE.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.w076532
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w428159 : (κ : ℝ) * (m + 1) ≤ Θ ^ 3 := by
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    have hm1 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith [hS.w076532]
    calc (κ : ℝ) * (m + 1) ≤ Θ * Θ ^ 2 := mul_le_mul hS.w823281 hm1 (by positivity) w423507
      _ = Θ ^ 3 := by ring
  have w671688 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 hc) hS.w241964
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast Θ 3000, ← Real.rpow_mul w423507, ← Real.rpow_natCast Θ 3]
      norm_num
    rw [h3] at h2
    exact h2
  have hκ := w428159.trans w671688
  have w267859 : (N₁ : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) hN₁
  have w463522 : N₁ ≤ N := by
    have : (N₁ : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) w267859
    exact_mod_cast this
  have hsum := w621432.w799947 hT w595136 (Nat.cast_nonneg N₁) w267859 hκ
  have hact : ∀ D : w536022 κ m → ZMod N₁, Function.Bijective fun x : w799124 𝓔 N => w137588 x D :=
    fun D => w866674.w101127 𝓔 D
  have w242663 : 0 ≤ (κ : ℝ) * (m + 1) * N₁ / N := by positivity
  have hτ := w866674.w410304 (𝓔 := 𝓔) (N := N) (N₁ := N₁)
  have hh : Real.log (Fintype.piFinset fun _ : w536022 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have w220495 : ∀ i : ℕ, Le (w137588 (𝓔 := 𝓔) (N₁ := N₁))
      (w223211 (w := w) 1 fun a => w694338 v i (w877402 𝓔 N a))
      (w223211 1 (id : (w536022 κ m → ZMod N₁) → w536022 κ m → ZMod N₁))
      (2 * w001460 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro i
    refine ⟨hact, fun A X w611673 => ?_⟩
    simp only [w885705, one_smul]
    refine w920300.v193216.w779465.w490728 hact (fun a => w694338 v i (w877402 𝓔 N a)) id
      (w866674.w607817 𝓔 N)
      (fun e u x => x + w694338 v i (fun α => ((e α).val : ℤ)) - w694338 v i ((N : ℤ) • u))
      (fun e u x y hxy => by simpa using hxy) (fun a d => ?_) 0 _
      (fun a d => w866674.w329943 w463522 a d) w242663 hτ hh A X w611673
    simp only [w866674.w648737, w920300.v193216.w955243.w391567, w920300.v193216.w955243.w041351, id]
  have hright : w623087 (w889322.w780036 (w := w) (m : ℝ≥0) : w889322 w (w536022 κ m → ZMod N₁))
      (v113546 (fun _ => w223211 (w := w) 1 (id : (w536022 κ m → ZMod N₁) → w536022 κ m → ZMod N₁)) m) 0 := by
    intro X hX
    have h := w585374 (w := w) (Nat.zero_le m) (0 : ℤ)
      (fun (_ : w536022 κ m → ZMod N₁) (_ : Unit × Fin (0 + 1)) => (0 : ℤ)) X hX
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    convert h using 2
    simp [w889322.w780036, w062687, v211162, w184575]
  refine w879698 (w226161 (w544287 hact m
    (t := fun i => w223211 (w := w) 1 fun a => w694338 v i (w877402 𝓔 N a))
    (y := fun _ => w223211 (w := w) 1 (id : (w536022 κ m → ZMod N₁) → w536022 κ m → ZMod N₁))
    (δ := fun _ => 2 * w001460 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3))
    (fun i _ => w220495 i)) (w654650 m v _) hright) hsum

end w920300.Filter.w065548.w653701

end
