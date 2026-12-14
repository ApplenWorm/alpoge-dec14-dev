module
public import P.M83858
public import P.M63189
import P.M46889
import P.M91757
import P.M27174
import P.M43214

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.Filter

theorem w349048 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r κ : ℕ), 1 ≤ κ →
    ∃ (E : Finset (Fin κ → Fin (r + 1) → ℤ)) (w494532 : ℝ), E.Nonempty ∧
      w494532 ≤ (((r + 1) * κ : ℕ) : ℝ) ^ 2 * C ^ r ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ w494532) ∧
      ∀ (N : ℕ) [NeZero N],
        ∑ v, v599770 v * ∑ i : Fin r,
            w357961.w932335.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) =>
              fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
                v996149 v (w934137 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
          r * w357961.w932335.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) +
            κ * (w625294 r : ℝ) * w868153 + r * (Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 4) := by
  obtain ⟨C0, w819175, hQ⟩ := w992593
  refine ⟨360 * C0 ^ 2, by nlinarith, ?_⟩
  intro r κ hκ
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    refine ⟨{0}, 0, Finset.singleton_nonempty _, by positivity, ?_, ?_⟩
    · intro y hy k l
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
    · intro N _
      have hN : w625294 0 = 0 := by
        unfold w625294
        exact Nat.choose_eq_zero_of_lt (by norm_num)
      simp [hN]
  have w110546 : (1 : ℝ) ≤ (((r + 1) * κ : ℕ) : ℝ) := by
    have : 1 ≤ (r + 1) * κ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
    exact_mod_cast this
  have w826431 : (((r + 1) * κ : ℕ) : ℝ) = ((r : ℝ) + 1) * κ := by push_cast; ring
  set d : ℝ := (((r + 1) * κ : ℕ) : ℝ) with hd
  have w285149 : 1 ≤ C0 ^ r := one_le_pow₀ w819175
  have w107759 : 0 ≤ C0 ^ r := zero_le_one.trans w285149
  set P : ℝ := (3 * C0) ^ r with hP
  have hP1 : C0 ^ r ≤ P := pow_le_pow_left₀ (by linarith) (by linarith) r
  have w924851 : 1 ≤ P := w285149.trans hP1
  set R : ℝ := 15 * d * P with hR
  have w157310 : 0 < R := by rw [hR]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have w977415 : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have key : P * (1 / 3) ^ r = C0 ^ r := by rw [hP, ← mul_pow]; congr 1; ring
  have hσ : ∀ v l, 14 * d ≤ R * sd r v l * Real.sqrt (2 * Real.pi) := by
    intro v l
    have h1 := w284641 r v l
    have h2 : 0 ≤ 15 * d * P := mul_nonneg (by linarith) (by linarith)
    have h3 : 15 * d * P * (1 / 3) ^ r ≤ 15 * d * P * sd r v l := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ 15 * d * P * sd r v l := mul_nonneg h2 (w166840.w733866 r v l).le
    have h5 : 15 * d * P * (1 / 3) ^ r = 15 * d * C0 ^ r := by rw [mul_assoc, key]
    rw [hR]
    nlinarith only [h3, h4, h5, w977415, w285149, w110546]
  obtain ⟨E, w701250, w089491, w478591⟩ := w166840.w235347 hκ w157310 (fun l => hσ 2 l)
  rw [← hd] at w089491 w478591
  have w175968 : 0 ≤ R * (8 * d * C0 ^ r) := mul_nonneg w157310.le (by nlinarith only [w110546, w107759])
  refine ⟨E, R * (8 * d * C0 ^ r), w701250, ?_, ?_, ?_⟩
  · have e1 : R * (8 * d * C0 ^ r) = 120 * d ^ 2 * (3 * C0 ^ 2) ^ r := by
      rw [hR, hP, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have e2 : (360 * C0 ^ 2) ^ r = 120 ^ r * (3 * C0 ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have h120 : (120 : ℝ) ≤ 120 ^ r := le_self_pow₀ (by norm_num) hr.ne'
    have hX : 0 ≤ d ^ 2 * (3 * C0 ^ 2) ^ r := by positivity
    rw [e1, e2]
    nlinarith only [mul_le_mul_of_nonneg_right h120 hX]
  · intro y hy k l
    have hq := w089491 y hy
    have w834736 : ∀ x : Fin (r + 1) → ℝ, 0 ≤ w553413 r x := fun x => by
      rw [← w087487 r 0 x]; positivity
    have hk : w553413 r (fun l => (y k l : ℝ)) ≤ w166840.w297251 r κ (fun k l => (y k l : ℝ)) := by
      unfold w166840.w297251
      exact Finset.single_le_sum (f := fun k => w553413 r (fun l => (y k l : ℝ)))
        (fun k _ => w834736 _) (Finset.mem_univ k)
    have hl : (y k l : ℝ) ^ 2 ≤ ∑ l', (y k l' : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun l' => (y k l' : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h2 := (hQ r (fun l => (y k l : ℝ))).2
    have w376869 : 1 ≤ 8 * d * C0 ^ r := by nlinarith only [w110546, w285149]
    have w004267 : 8 * d * C0 ^ r ≤ (8 * d * C0 ^ r) ^ 2 := by nlinarith only [w376869]
    have w754179 : (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hk.trans hq.le) w107759
      linarith only [hl, h2, this]
    have hsq : (y k l : ℝ) ^ 2 ≤ (R * (8 * d * C0 ^ r)) ^ 2 := by
      calc (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := w754179
        _ = R ^ 2 * (8 * d * C0 ^ r) := by ring
        _ ≤ R ^ 2 * (8 * d * C0 ^ r) ^ 2 := mul_le_mul_of_nonneg_left w004267 (sq_nonneg R)
        _ = (R * (8 * d * C0 ^ r)) ^ 2 := by ring
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg w175968)
  intro N _
  haveI : Nonempty E := w701250.to_subtype
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have w624816 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have w595136 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have w221876 : R ≠ 0 := w157310.ne'
  have w751008 : 0 < (N : ℝ) * R := mul_pos (by linarith) w157310
  have h1 := w166840.w930771 (Ω := E × (Fin κ → Fin (r + 1) → ZMod N)) (κ := κ)
    (fun ω => w934137 (N := N) ω.1.1 ω.2) w751008
  beta_reduce at h1
  refine h1.trans ?_
  have hper : ∀ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      w166840.w297251 r κ (fun k l => (w934137 (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2) ≤
        w166840.w297251 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4 := by
    intro ω
    set y : Fin κ → Fin (r + 1) → ℝ := fun k l => (ω.1.1 k l : ℝ) with hy
    set u : Fin κ → Fin (r + 1) → ℝ := fun k l => ((ω.2 k l).val : ℝ) / N with hu
    have hT : (fun k l => (w934137 (N := N) ω.1.1 ω.2 k l : ℝ)) = (N : ℝ) • (y + u) := by
      funext k l
      have e : (N : ℝ) * (((ω.2 k l).val : ℝ) / N) = (ω.2 k l).val := by field_simp
      simp only [w934137, hy, hu, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [mul_add, e]
    have w869645 : w166840.w297251 r κ (fun k l => (w934137 (N := N) ω.1.1 ω.2 k l : ℝ)) =
        (N : ℝ) ^ 2 * w166840.w297251 r κ (y + u) := by
      rw [hT, w166840.w366574]
    obtain ⟨X, hX2, hXe⟩ := w166840.w843044 r κ y u
    have hy0 := w166840.w698309 r κ y
    have hu0 := w166840.w698309 r κ u
    have hyb : w166840.w297251 r κ y < 8 * d * R ^ 2 := w089491 _ ω.1.2
    have hu1 : ∀ k l, (u k l) ^ 2 ≤ 1 := by
      intro k l
      have w812651 : (0 : ℝ) < N := by linarith
      have h0 : (0 : ℝ) ≤ u k l := div_nonneg (Nat.cast_nonneg _) w812651.le
      have w860464 : u k l ≤ 1 := by
        rw [hu]
        rw [div_le_one w812651]
        exact_mod_cast (ZMod.val_lt (ω.2 k l)).le
      nlinarith only [h0, w860464]
    have w777486 : ∀ k, w553413 r (u k) ≤ C0 ^ r * (r + 1) := by
      intro k
      have h := (hQ r (u k)).1
      have hs : ∑ l, (u k l) ^ 2 ≤ ∑ _l : Fin (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => hu1 k l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      push_cast at hs
      linarith only [h, mul_le_mul_of_nonneg_left hs w107759]
    have w108786 : w166840.w297251 r κ u ≤ P * d := by
      calc w166840.w297251 r κ u = ∑ k, w553413 r (u k) := rfl
        _ ≤ ∑ _k : Fin κ, C0 ^ r * (r + 1) := Finset.sum_le_sum fun k _ => w777486 k
        _ = C0 ^ r * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w826431]; ring
        _ ≤ P * d := mul_le_mul_of_nonneg_right hP1 (by linarith)
    have w717890 : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [w924851]) w924851
    have w043364 : 200 * d ^ 2 * P ≤ R ^ 2 := by
      have e : (15 * d * P) ^ 2 = 225 * (d ^ 2 * P ^ 2) := by ring
      have h0 : 0 ≤ d ^ 2 * P := mul_nonneg (sq_nonneg d) (by linarith only [w924851])
      rw [hR, e]; linarith only [mul_le_mul_of_nonneg_left w717890 (sq_nonneg d), h0]
    have w657749 : X ^ 2 ≤ 8 * d ^ 2 * R ^ 2 * P := by
      calc X ^ 2 ≤ w166840.w297251 r κ y * w166840.w297251 r κ u := hX2
        _ ≤ (8 * d * R ^ 2) * (P * d) :=
          mul_le_mul hyb.le w108786 hu0 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [w110546])) (sq_nonneg R))
        _ = 8 * d ^ 2 * R ^ 2 * P := by ring
    have w948457 : X ≤ R ^ 2 / 5 := by
      nlinarith only [w657749, mul_le_mul_of_nonneg_left w043364 (sq_nonneg R), sq_nonneg R, sq_nonneg X]
    have w122337 : w166840.w297251 r κ u ≤ R ^ 2 / 20 := by
      have h0 : 0 ≤ P * d := mul_nonneg (by linarith only [w924851]) (by linarith only [w110546])
      nlinarith only [w108786, w043364, mul_le_mul_of_nonneg_left w110546 h0, sq_nonneg R]
    have w181890 : 0 < 2 * R ^ 2 := by positivity
    rw [w869645, hXe]
    rw [show (N : ℝ) ^ 2 * (w166840.w297251 r κ y + 2 * X + w166840.w297251 r κ u) / (2 * ((N : ℝ) * R) ^ 2) =
        (w166840.w297251 r κ y + 2 * X + w166840.w297251 r κ u) / (2 * R ^ 2) by field_simp]
    rw [div_add' _ _ _ w181890.ne', div_le_div_iff_of_pos_right w181890]
    linarith only [w948457, w122337, sq_nonneg R]
  have w889731 : (0 : ℝ) < E.card := by exact_mod_cast w701250.card_pos
  have w382820 : (0 : ℝ) < Fintype.card (Fin κ → Fin (r + 1) → ZMod N) := by
    exact_mod_cast Fintype.card_pos
  have w156383 : (∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      w166840.w297251 r κ (fun k l => (w934137 (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2)) /
        (Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) : ℝ) ≤
      (∑ y ∈ E, w166840.w297251 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card + 1 / 4 := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hper ω
    have w560534 : ∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
        (w166840.w297251 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4) =
        (Fintype.card (Fin κ → Fin (r + 1) → ZMod N) : ℝ) *
          (∑ y ∈ E, w166840.w297251 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2) + E.card / 4) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_coe_sort E (fun y => w166840.w297251 r κ (fun k l => (y k l : ℝ)) /
          (2 * R ^ 2)), Fintype.card_coe]
      ring
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hsum
      _ = _ := w560534
      _ = _ := by field_simp
  have w573582 : ∀ l : Fin (r + 1), 0 ≤ (r : ℝ) - ((l : ℕ) : ℝ) := by
    intro l
    have : ((l : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    linarith only [this]
  have w167635 : ∀ v l, Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d) +
        Real.log (sd r v l) := by
    intro v l
    have w361782 := w166840.w733866 r v l
    have w344415 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hx : 0 < R * sd r v l * Real.sqrt (2 * Real.pi) := mul_pos (mul_pos w157310 w361782) w344415
    have h1 := w166840.w674946 hN1 hx
    have h2 : Real.log (R * sd r v l * Real.sqrt (2 * Real.pi)) =
        Real.log R + Real.log (sd r v l) + Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_mul (mul_pos w157310 w361782).ne' w344415.ne', Real.log_mul w221876 w361782.ne']
    have h3 : 1 / (R * sd r v l * Real.sqrt (2 * Real.pi)) ≤ 1 / (14 * d) :=
      one_div_le_one_div_of_le (by linarith) (hσ v l)
    rw [show (N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) =
      N * (R * sd r v l * Real.sqrt (2 * Real.pi)) by ring]
    linarith only [h1, h2, h3]
  set c0 : ℝ := Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d)
    with hc0
  have hS1 : ∑ v, v599770 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
      Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      r * (r + 1) * c0 + (r * ∑ l, Real.log (sd r 2 l) + (w625294 r : ℝ) * w868153) := by
    calc _ ≤ ∑ v, v599770 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
          (c0 + Real.log (sd r v l)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (w167635 v l) (w573582 l))
            (w166840.w008539 v).le
      _ = (∑ v, v599770 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ))) * c0 +
          ∑ v, v599770 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [w474348 r 2]
          simp only [w166840.w220464]
          rw [← Finset.sum_mul, w166840.w990926]
          ring
  have w646408 : ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
      (r + 1) * (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + ∑ l, Real.log (sd r 2 l) := by
    have w344415 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have e : ∀ l : Fin (r + 1), Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
        (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + Real.log (sd r 2 l) := by
      intro l
      have w361782 := w166840.w733866 r 2 l
      rw [Real.log_mul (mul_pos w157310 w361782).ne' w344415.ne', Real.log_mul w221876 w361782.ne']
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [w646408] at w478591
  have hpr : ∀ a : E × (Fin κ → Fin (r + 1) → ZMod N),
      w357961.w932335.v780494 (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω = a) =
        1 / Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) := by
    intro a
    unfold w357961.w932335.v780494
    rw [Finset.card_eq_one.2 ⟨a, by ext; simp⟩]
    simp
  have hH : w357961.w932335.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) =
      Real.log E.card + κ * ((r + 1) * Real.log N) := by
    rw [w357961.w932335.w293663 hpr, Fintype.card_prod, Fintype.card_coe]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.log_mul w889731.ne' (pow_ne_zero _ (pow_ne_zero _ w595136)), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have w686054 : (κ : ℝ) * ((r : ℝ) * (r + 1) * (1 / (14 * d))) = r / 14 := by
    have w336326 : (κ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [w826431]
    field_simp
  rw [hH]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have A1 := mul_le_mul_of_nonneg_left w156383 hr0
  have A2 := mul_le_mul_of_nonneg_left hS1 w336326
  have w800264 := mul_le_mul_of_nonneg_left w478591 hr0
  rw [hc0] at A2
  linarith only [A1, A2, w800264, w686054, hr0]

end w920300.Filter
