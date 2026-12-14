module

public import P.M91463
public import P.M71440
public import P.M68962
public import P.M75229

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

theorem w487669 : ∀ (ce c : ℕ)  (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → w189047) (D R o e U δ δ₁ w943200 w801927 em : ℝ) (ν : ℝ),
    v724991 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ w943200 w801927 em →
    ∀ s : w740721 w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200
      w801927 em, w117493 s.y ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by
  intro ce c Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o e U δ δ₁ w943200 w801927 em ν H s
  have w857782 : 1 ≤ sc.T := (one_le_pow₀ (by linarith [H.step.ge] : (1 : ℝ) ≤ Θ)).trans H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith) c) H.w370779.w712866
  have hmn : m ≤ sc.n := by
    have hm := H.w206267
    rw [← H.n_eq] at hm
    exact_mod_cast hm
  have w387727 : η ≤ 1 / 50 := H.w551512.trans (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by positivity
  unfold w117493
  split_ifs with hX
  · set X := hX.choose with w836095
    have w815779 : w369767 X := hX.choose_spec
    obtain ⟨w872185, w791017, hgm, hgr, w752278⟩ := s.w305471
    have hd := w752278 X w815779
    have h1 : w369767 fun o => (X o).1 :=
      w063112.w812984 (E := fun o => (X o).1) (E' := fun o => (X o).2) w815779
    have h2 : w369767 fun o => (X o).2 :=
      w063112.w949131 (E := fun o => (X o).1) (E' := fun o => (X o).2) w815779
    have nm := w243482.w781025 w857782 hh H.w890138 w387727 hmn
      (fun α => w920300.v599355.w594127.w206696.w781461 (H.w191703 α) _) w872185 hgm _ h1
    have w962180 := w243482.w781025 w857782 hh H.w890138 w387727 hmn
      (fun α => w920300.v599355.w594127.w206696.w342970 (H.w191703 α) _) w791017 hgr _ h2
    have w046396 : w225675 ((w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322)).Y X) ≤
        Real.sqrt ((m + 1) * Fintype.card σ) + Real.sqrt ((m + 1) * Fintype.card σ) := by
      have hb := w903466.w933315 ((w889322.v361912 fun α => (w872185 α).tow889322).Y fun o => (X o).1)
        ((w889322.v361912 fun α => (w791017 α).tow889322).Y fun o => (X o).2) 0 0
      rw [w903466.w360789] at hb
      exact hb.trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt nm))
        ((le_abs_self _).trans (Real.abs_le_sqrt w962180)))
    have hsq : Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have he : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
      have h0 := H.w174030
      have w918091 := H.w270443
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hsq
    have w631905 := dist_triangle (s.y.Y X)
      ((w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322)).Y X) 0
    change w225675 (s.y.Y X) ≤ _
    have hn : w225675 (s.y.Y X) = dist (s.y.Y X) 0 := rfl
    have hn' : w225675 ((w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322)).Y X) =
        dist ((w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322)).Y X) 0 := rfl
    linarith
  · exact hpos

end w920300.v599355.w046837
