import P.M47853
import P.M40106

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w193593
open MvPolynomial Matrix Finset
open scoped Classical

theorem v496380 : w689938 := fun s ζ F R o B a n => by
  have up : ∀ {x j}, x ≤ A j R → j ≤ 9 → x ≤ F^[1] R := fun p l => o.w349825 (k := 0) p l
  have w669257 : 0 < R := lt_of_lt_of_le (by decide) B
  have N2 : 4004000 * R ≤ A 2 R := w693945.v665522 B (w693945.v665522 (a := 2002) (b := 2000) B (w693945.w220534 B (by decide)) (w693945.w220534 B (by decide))) (w693945.v381367 le_rfl)
  have w447294 : 4004000 * R + 2 ≤ A 3 R := w693945.ad B N2 (w693945.w220534 B (by decide))
  have w314287 : ((4004000 * R : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have w685942 := fun t => v364617.w739387 (t := t) w669257
  generalize 4004000 * R = N at *
  let T := Fintype.piFinset fun _ : Fin a => (Icc (-A 3 R : ℤ) (A 3 R) ×ˢ Icc (-A 3 R : ℤ) (A 3 R) ×ˢ range 2003).filter (v364617 N)
  refine ⟨#T, up (j := 8) ?_ (by decide), fun _ => a, fun i w j => (w130284 ((T.equivFin.symm i).1 j) + ((T.equivFin.symm i).1 j).2.2 * w j) / N,
    fun i => ?_, fun p m => ?_⟩
  · have b : A 3 R + 1 + A 3 R ≤ A 5 R := w693945.ad B (w693945.ad B le_rfl (w693945.w220534 B (by decide))) (w693945.up le_rfl)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine w693945.w857491 B ((card_filter_le _ _).trans ?_) (w693945.v381367 n)
    rw [card_product, card_product, Int.card_Icc, card_range, show ((A 3 R : ℤ) + 1 - -A 3 R).toNat = A 3 R + 1 + A 3 R by omega]
    exact w693945.v665522 B (w693945.up b) (w693945.v665522 B b (w693945.w220534 B (by decide)))
  · have k : ∀ j, v364617 N ((T.equivFin.symm i).1 j) := fun j => (mem_filter.1 (Fintype.mem_piFinset.1 (T.equivFin.symm i).2 j)).2
    beta_reduce
    generalize (T.equivFin.symm i).1 = t at k ⊢
    obtain ⟨L, l, d⟩ := w704108 (fun j => w130284 (t j)) (e := fun j => (t j).2.2) (fun j => Nat.cast_ne_zero.2 (k j).1.ne') w314287
    have n' := up (w693945.v381367 (j := 0) n) (by decide)
    refine ⟨⟨⟨n', n', a, n', _, ⟨fun x _ => (d x).1, fun i j => ⟨C (L (Pi.single j 1) i), by simp, fun x _ => by
      rw [eval_C]; exact congrArg (· (Pi.single j 1) i) (d x).2⟩⟩, fun j => ⟨_, (((((((w447730.v284890 N).mul (.X none)).v121055
        ((w447730.v284890 (t j).2.2).mul (.X (some j)))).v121055 ((w447730.int (t j).1).mono (Nat.zero_le _) le_rfl)).pow 2).add
          (((w447730.int (t j).2.1).pow 2).mono (Nat.zero_le _) le_rfl))).v116123 (up (w693945.w220534 (j := 0) B (by decide)) (by decide))
            (up (j := 6) ?_ (by decide)), fun z => ?_, fun x _ => ?_⟩, fun j => ⟨j, fun _ _ => rfl⟩⟩, fun x _ => by rw [(d x).2]; exact l⟩,
      fun x m j => (w685942 _ (k j) (m j) (m j).2).1, fun x m y m' =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (w685942 _ (k j) (m j) (m' j).2).2⟩
    · rw [mul_one, mul_one]
      exact w693945.ad B (w693945.w857491 B (w693945.ad B (w693945.ad B N2 (w693945.w220534 B ((k j).2.1.trans (by decide)))) ((k j).box.1.trans w447294)) (w693945.w220534 B (by decide)))
        (w693945.w857491 B (w693945.up ((k j).box.2.trans w447294)) (w693945.w220534 B (by decide)))
    · have := congrArg (eval fun o : Option (Fin a) => o.elim ((((t j).1 : ℂ) + 1) / N) 0) z
      simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, Pi.zero_apply, mul_zero, sub_zero,
        mul_div_cancel₀ _ w314287, add_sub_cancel_left, map_zero] at this
      exact (by positivity : (0 : ℤ) < 1 ^ 2 + (t j).2.1 ^ 2).ne' (by exact_mod_cast this)
    · simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, mul_div_cancel₀ _ w314287, w130284]
      linear_combination ((t j).2.1 : ℂ) ^ 2 * Complex.I_sq
  · choose t w k q e using fun j => w623496 (N := N) (mul_ne_zero w314287 (m j).1) (by
      rw [norm_mul, Complex.norm_natCast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (m j).2)
    refine ⟨T.equivFin ⟨t, Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨?_, k j⟩⟩, w, q, funext fun j => ?_⟩
    · have := (k j).box
      have := (k j).2.1
      simp only [mem_product, mem_Icc, mem_range]
      omega
    · simp only [Equiv.symm_apply_apply, e, mul_div_cancel_left₀ _ w314287]

end w399838.v999912.w193593
