module
public import P.M62262
public import P.M71202
public import P.M35996

@[expose] public section

noncomputable section

namespace w387988.w206840

open Module w351061 w804548 w439130.V.w618655

variable {F : Type} [Field F] {d : ℕ}

private theorem w539381 (f : w804548 F d) (α : Fin 2 → F) (m : ℕ) :
    f.v718188 α (m + 1) = f.apply (f.v718188 α m) :=
  Function.iterate_succ_apply' _ _ _

private theorem w250634 (f : w804548 F d) {α : Fin 2 → F}
    (hα : ¬ f.w801820 α) {m k : ℕ} (hm : f.v718188 α m 1 = 0) (hk : f.v718188 α k 1 = 0) :
    m = k := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with h | h
  · exact hα ⟨m, k, h, by simp [w668485, hm, hk]⟩
  · exact hα ⟨k, m, h, by simp [w668485, hm, hk]⟩

private theorem w161307 (f : w804548 F d) {α : Fin 2 → F} (hα : ¬ f.w801820 α)
    {m k : ℕ} (hm : f.v718188 α m 1 ≠ 0) (hk : f.v718188 α k 1 ≠ 0)
    (h : v449027 (f.v718188 α m) = v449027 (f.v718188 α k)) : m = k := by
  rw [v449027, v449027, div_eq_div_iff hm hk] at h
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with hlt | hlt
  · exact hα ⟨m, k, hlt, by rw [w668485]; linear_combination h⟩
  · exact hα ⟨k, m, hlt, by rw [w668485]; linear_combination -h⟩

variable [NumberField F]

private theorem w414812 (x : Fin 2 → F) : 0 ≤ w433031 x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

section Growth

variable {f : w804548 F d} {α : Fin 2 → F} {C : ℝ} (hd : 2 ≤ d)
  (h : ∀ x, d * w433031 x ≤ w433031 (f.apply x) + C)
include hd h

private theorem w028071 (m : ℕ) :
    2 * w433031 (f.v718188 α m) ≤ w433031 (f.v718188 α (m + 1)) + C := by
  rw [w539381]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h (f.v718188 α m), w414812 (f.v718188 α m)]

private theorem v812981 (N : ℕ) :
    ∑ m ∈ Finset.range N, w433031 (f.v718188 α m) ≤
      w433031 (f.v718188 α N) - w433031 (f.v718188 α 0) + N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [w028071 hd h (α := α) N]

private theorem w303803 (m k : ℕ) :
    2 ^ k * (w433031 (f.v718188 α m) - C) ≤ w433031 (f.v718188 α (m + k)) - C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc]
    linarith [w028071 hd h (α := α) (m + k)]

end Growth

private theorem w001813 {G : ℕ → ℕ} (hpc : w689394 G) {g : ℕ} (hF : finrank ℚ F ≤ g)
    {f : w804548 F d} {α : Fin 2 → F} (hα : ¬ f.w801820 α) {C n : ℕ}
    (hn : ∀ m ≤ n, w433031 (f.v718188 α m) ≤ C + 1) : n ≤ G (C + 1 + g) := by
  classical
  set S := (Finset.range (n + 1)).filter fun m => f.v718188 α m 1 ≠ 0
  have hT : ((Finset.range (n + 1)).filter fun m => ¬ f.v718188 α m 1 ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm k hk => ?_
    simp only [Finset.mem_filter, not_not] at hm hk
    exact w250634 f hα hm.2 hk.2
  have hS := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (fun m => f.v718188 α m 1 ≠ 0)
  have hinj : Set.InjOn (fun m => v449027 (f.v718188 α m)) S := fun m hm k hk w062960 =>
    w161307 f hα (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hk).2 w062960
  have hsub : (↑(S.image fun m => v449027 (f.v718188 α m)) : Set F) ⊆
      {x : F | ht x ≤ ((C + 1 + g : ℕ) : ℝ)} := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Set.mem_ofPred_eq]
    rw [w432796 F _ hm.2]
    have := hn m (by omega)
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hcard := (Set.encard_le_encard hsub).trans (hpc (C + 1 + g) F (by omega))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hcard
  have := ENat.natCast_le_natCast.1 hcard
  rw [Finset.card_range] at hS
  change S.card + _ = n + 1 at hS
  omega

theorem w007914 : w351838 := by
  intro G G' hGG' w800715 hpc g F _ _ d f α hF hd hf _ hα N
  have hG := hGG'.1
  have w130709 := w800715 g F d f (by omega) hf
  set K := G (G g + 1 + g)
  have h1 : G g ≤ G^[1] g := by simp
  have h0 : 1 ≤ G^[1] g := by
    have := hG.w188650 g
    rw [Function.iterate_one]
    omega
  have hK : K + 1 ≤ G' g := by
    have h2 : G g + 1 ≤ G^[2] g := hG.v707039 h1 h0
    have h3 : G g + 1 + g ≤ G^[3] g := hG.v707039 h2 (hG.w016201 2 g)
    exact hGG'.le (hG.v707039 (hG.v073861 h3) (hG.up h0 (by norm_num))) (by norm_num)
  have w110354 : 1 < w433031 (f.v718188 α (K + 1)) - G g := by
    by_contra hle
    refine absurd (w001813 hpc hF hα (n := K + 1) (C := G g) fun m hm => ?_) (by omega)
    have w462571 := w303803 hd w130709 (α := α) m (K + 1 - m)
    rw [Nat.add_sub_cancel' hm] at w462571
    have w313712 : (1 : ℝ) ≤ 2 ^ (K + 1 - m) := one_le_pow₀ one_le_two
    nlinarith [w414812 (f.v718188 α m)]
  refine ⟨(v812981 hd w130709 N).trans ?_, fun hN => ?_⟩
  · have w868705 : (G g : ℝ) ≤ G' g := by exact_mod_cast hGG'.le h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left w868705 (Nat.cast_nonneg (α := ℝ) N)
    linarith [w414812 (f.v718188 α         0)]
  · have w462571 := w303803 hd w130709 (α := α) (K + 1) (N - (K + 1))
    rw [Nat.add_sub_cancel' (by omega)] at w462571
    have h2 : (2 : ℝ) ^ (N - G' g) ≤ 2 ^ (N - (K + 1)) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℝ) < 2 ^ (N - (K + 1)) := by positivity
    have := mul_lt_mul_of_pos_left w110354 hpos
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]

end w387988.w206840
