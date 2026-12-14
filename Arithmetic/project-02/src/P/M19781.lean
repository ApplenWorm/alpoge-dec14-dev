import P.M87277
import P.M54676

noncomputable section

namespace w439130.w902588.Height

open Module v581810
open scoped NNReal Classical

theorem w706307 : w701254 := by
  intro cl al w942729 bu co w324956 w145921 w446746 L Ω F _ _ _ _ _ _ t ht hg C x
  choose S M hM hB _ using w942729 L Ω F t ht hg C
  set μ : w267866 L t → ℝ≥0 := fun b => v851782 (M b) C.X b.1 x
  have w974735 : ∀ b : w267866 L t, ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ C.X.R n 0, x.v494659 (j - n * C.X.K x) q →
      b.1 (v325187 C.X n x.v901826 x j q) * μ b ^ (n + j) ≤ w460837 C.X n b.1 q := fun b =>
    w324956 L Ω F t ht hg C.X b (S b) (M b) (hM b) x
  have hunit : ∀ b : w267866 L t, ∃ s ∈ C.X.R 3 0, w460837 C.X 3 b.1 s ≤ 1 ∧
      b.1 (v325187 C.X 3 x.v901826 x 0 s) * μ b ^ 3 = 1 := fun b =>
    w145921 L Ω F t ht hg C.X b (S b) (M b) (hM b) (hB b) x
  refine ⟨v463997 fun b => w553964 (μ b), μ, fun b => ⟨w974735 b, hunit b⟩, ?_, rfl⟩
  by_cases w713276 : Nonempty (w267866 L t)
  swap
  · exact ⟨⟨⟨⊥, inferInstance⟩, fun b => (w713276 ⟨b⟩).elim⟩,
      ⟨1, one_ne_zero, fun b => (w713276 ⟨b⟩).elim⟩⟩
  obtain ⟨b₀⟩ := w713276
  have w484628 : x.v121985 x.v901826 = 1 := x.w768506 cl.w477299
  obtain ⟨w081924, w239453, -⟩ := co Ω F C.X x x.v901826 w484628
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => v325187 C.X 3 x.v901826 x 0 q
      map_add' := fun q q' => by simp only [v325187, add_div]; exact w081924 0 _ _
      map_smul' := fun c q => by simp only [v325187, smul_div_assoc, RingHom.id_apply, smul_eq_mul]; exact w239453 0 c _ }
  have w183632 : ∀ b : w267866 L t, ∀ s, b.1 (v325187 C.X 3 x.v901826 x 0 s) * μ b ^ 3 = 1 →
      v325187 C.X 3 x.v901826 x 0 s ≠ 0 ∧ μ b ^ 3 ≠ 0 := fun b s he =>
    ⟨fun h0 => by rw [h0, map_zero, zero_mul] at he; exact zero_ne_one he,
      fun h0 => by rw [h0, mul_zero] at he; exact zero_ne_one he⟩
  have w870537 : v114827 fun b => w553964 (μ b ^ 3) := by
    refine (w446746 L Ω t ht F (C.ν 3) (C.X.R 3 0) l (fun b => μ b ^ 3) (bu L Ω F t ht hg C 3 (by norm_num)).1
      ?_ ?_).1 fun b => ⟨fun v w573381 => ?_, ?_⟩
    · obtain ⟨s, hs, -, he⟩ := hunit b₀
      exact ⟨s, hs, (w183632 b₀ s he).1⟩
    · intro b
      obtain ⟨s, -, -, he⟩ := hunit b
      exact (w183632 b s he).2
    · have w112245 : x.v494659 (((0 : ℕ) : ℤ) - 3 * C.X.K x) v := by
        have := (cl.w335429 Ω F (3 • C.X.K + 0) v).1 w573381 x
        simpa using this
      have h := w974735 b 3 (by norm_num) 0 v w573381 w112245
      simp only [Nat.cast_zero, add_zero, zpow_ofNat] at h
      exact h
    · obtain ⟨s, hs, hn, he⟩ := hunit b
      refine ⟨s, hs, (w183632 b s he).1, ?_⟩
      show w460837 C.X 3 b.1 s ≤ b.1 (v325187 C.X 3 x.v901826 x 0 s) * μ b ^ 3
      rw [he]
      exact hn
  have h := (al.mean L Ω t ht).map₂ (fun u _ => u / 3) _ _ (zero_div 3) w870537 w870537
  convert h using 2 with b
  rw [w814998]
  push_cast
  ring

end w439130.w902588.Height
