import P.M77903
import P.M45514

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w104513
open w581521 w581521.w063846 w581521.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : w063846} {N : Fin a → w295602 D.n ℚ} {R : ℕ} {x y y' w : w295602 D.n ℝ}

theorem w737859 (z : V a) : ad D.L ℂ (w366591 N z) = ∑ j, z j • (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := by
  simp only [w366591, w963047, w758509]
  refine sum_congr rfl fun j _ => congrArg _ (Matrix.ext fun p q => ?_)
  simp [ad, v337716, w729349, Matrix.sum_apply]
theorem w823203 (h : w146726 R N) (z z' w855427 : V a) : ad D.L ℂ (w366591 N z) * ad D.L ℂ (w366591 N z') * ad D.L ℂ (w366591 N w855427) = 0 := by
  simp only [w737859, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (h.2.2 _ _ _).2, map_zero, smul_zero, sum_const_zero]
theorem add (h : w146726 R N) (z z' : V a) : D.e2 (w366591 N (z + z')) = D.e2 (w366591 N z) * D.e2 (w366591 N z') := by
  have k : Commute (ad D.L ℂ (w366591 N z)) (ad D.L ℂ (w366591 N z')) := by
    rw [w737859, w737859]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← w343292, (h.2.2 i j i).1, w611040])
  show w651116 _ = w651116 _ * w651116 _
  rw [← w451417 k (w823203 h _ _ _) (w823203 h _ _ _)]
  simp only [w737859, Pi.add_apply, add_smul, sum_add_distrib]
theorem v387518 (h : w146726 R N) (hx : x ∈ D.X) {z z' : V a} (t : D.w062698 (w366591 N z) x y) : D.w062698 (w366591 N z') y y' ↔ D.w062698 (w366591 N (z' + z)) x y' := by
  have w109143 := fun z => (w337615 D).1 (w366591 N z) ((pow_three' _).trans (w823203 h z z z))
  have := (((w337615 D).2.2 x hx).2.2.2 _ y (w109143 z) t).2.1 _ y' (w109143 z')
  rwa [← add h] at this
theorem w112052 (hx : x ∈ D.X) : D.w062698 (w366591 N 0) x x := ⟨hx, by simp [w366591, e2, w611040]⟩
theorem ex (h : w146726 R N) (w603763 : ∀ j, v010796 (w729349 (N j))) (hx : x ∈ D.X) (z : V a) (i : ∀ j, 0 ≤ (z j).im) : ∃ y, D.w062698 (w366591 N z) x y := by
  rw [← univ_sum_single z]
  refine Finset.induction_on univ ⟨x, w112052 hx⟩ fun j s u ⟨y, t⟩ => ?_
  obtain ⟨y', t'⟩ := w603763 j _ (i j) y t.1
  exact ⟨y', sum_insert (f := fun j => Pi.single j (z j)) u ▸ (v387518 h hx t).1 (by simpa [w366591, Pi.single_apply] using t')⟩
theorem w174531 (c : ℂ) (r : Fin a → ℝ) : (w366591 N fun j => c * r j) = c • v337716 (U (w729349 ∘ N) r) := funext fun i => by
  simp [w366591, U, v337716, mul_sum, mul_assoc]
theorem w753228 {r : Fin a → ℝ} : w514675 (w729349 ∘ N) r x y ↔ D.w062698 (w366591 N fun j => I * r j) x y := by rw [w174531, w514675]
theorem w907076 (l : D.n ≤ X) (h : w488775 X k (D.w569409 y)) (v : w295602 D.n ℂ) : v565840 D y v ≤ (X : ℝ) ^ (k + 2) * ‖v‖ ^ 2 := by
  have s : ∀ (f : Fin D.n → ℂ) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ X * c := fun f c c0 u =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => u i).trans (by simp; gcongr))
  refine (Complex.re_le_norm _).trans ((s _ (‖v‖ * (X * (X ^ k * ‖v‖))) (by positivity) fun i => ?_).trans_eq (by ring))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine mul_le_mul (norm_le_pi_norm v i) (s _ _ (by positivity) fun j => ?_) (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_real _).trans_le (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem w099824 : v565840 D y (v337716 w) = w ⬝ᵥ D.w569409 y *ᵥ w := by rw [v565840, ← w801708]; simp [dotProduct, v337716]
theorem w076561 (w456038 : v575289) (s1 : v532899) (g : w207321 D R) (r : R ≤ X) {e h f : w295602 D.n ℝ} (w420966 : w279396 e h f) (w613781 : v010796 e) (n1 : ‖e‖ ≤ X) (w570428 : ‖h‖ ≤ X)
    (w074350 : ‖f‖ ≤ X) (hx : x ∈ D.X) (m : w488775 X 5 (D.w569409 x)) {t : ℝ} (t0 : 0 ≤ t) (tr : D.w062698 (I • v337716 (t • e)) x y) {c : ℤ} (w814908 : w514300 h c w)
    (w809400 : w144611 X 1 w) : (w ⬝ᵥ D.w569409 y *ᵥ w) * (1 + t) ^ c ≤ w731930 6 X := by
  rw [show I • v337716 (t • e) = (I * t) • v337716 e from funext fun i => by simp [v337716, mul_assoc]] at tr
  have b : w524132 X := le_trans g.w942729.1 r
  have w736149 : X ≤ X ^ 8 := (pow_one X).symm.trans_le (w794211 b (by decide))
  have w023526 : (X : ℝ) ≤ (X ^ 8 : ℕ) := Nat.cast_le.2 w736149
  have w623347 := w765902 5 X
  have nb : w731930 4 (X ^ 8) * X ^ 2 ≤ w731930 6 X := ((Nat.mul_le_mul ((w604282 4 (w849435 b)).trans_eq (w466836 4 1 X).symm)
    (Nat.pow_le_pow_left w623347 2)).trans_eq (pow_succ' ..).symm).trans ((w794211 (le_trans b w623347) (by decide)).trans (w849435 (le_trans b w623347)))
  rw [← w099824]
  refine (s1 D _ _ _ _ _ t (le_trans b w736149) (w478434 g.w942729.2 (r.trans w736149)) (w915505 tr.1) w420966 (n1.trans w023526) (w570428.trans w023526) (w074350.trans w023526) t0
    (fun v => ((w456038 D R _ g w420966.1 w613781 t t0 _ hx _ tr).1 v).trans ((mul_le_mul_of_nonneg_left (w907076 (g.w942729.2.1.trans r) m v) R.cast_nonneg).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 r) (by positivity)).trans_eq (by push_cast; ring)))) _ _ w814908).trans
    (le_trans ?_ (Nat.cast_le.2 nb))
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg X.cast_nonneg).2 fun r => (w809400 r).trans_eq (pow_one _)
theorem w881442 {e h f : w295602 D.n ℚ} (t : w279396 e h f) : w279396 (w729349 e) (w729349 h) (w729349 f) :=
  ⟨w069397 t.1, by rw [w412362, t.2.1], by rw [w412362, t.2.2.1]; ext; simp [w729349], by rw [w412362, t.2.2.2]; ext; simp [w729349]⟩
theorem w412024 (w456038 : v575289) (s1 : v532899) (hg : w399875) (sl : w310994) (g : w207321 D R) (w110838 : w146726 R N) (w603763 : ∀ j, v010796 (w729349 (N j)))
    {t : Fin a → ℝ} (w464246 : Antitone t) (t0 : ∀ j, 0 ≤ t j) (hx : x ∈ D.X) (w804753 : ‖x‖ ≤ R) (tr : D.w062698 (w366591 N fun j => I * t j) x y) :
    w987681 (A 3 R) y := by
  obtain ⟨h, f, P, l, sh, sf, d, sp, H⟩ := sl D R a N g.w942729.1 g.w942729.2 w110838 w603763
  have r : R < A 1 R := lt_ack_right 6 R
  have w080042 : ack 6 (A 1 R) ≤ A 3 R := (lt_ack_right 6 _).le
  generalize A 1 R = X at *
  have b : w524132 X := le_trans g.w942729.1 r.le
  have b' : 65536 ≤ X := b
  have w942729 : v721114 D.L X := w478434 g.w942729.2 r.le
  have n := w942729.1
  have r' : (R : ℝ) + 1 ≤ X := by exact_mod_cast r
  have w838305 : (X : ℝ) ^ 2 ≤ w731930 2 X := v638756 b (by nlinarith)
  have x1 : (X : ℝ) + 1 ≤ w731930 2 X := by nlinarith [v224196 b]
  have bp : w488775 X 1 (w810138.w163463 P) := fun i j => v930430 (sp i j)
  have w613781 : ∀ k, v010796 (U (w729349 ∘ N) (v157470 k)) := fun k w i x hx => w174531 w (v157470 k) ▸ ex w110838 w603763 hx _ fun j => by
    rw [v157470]; split_ifs <;> simpa using i
  have w420966 : ∀ k, w279396 (U (w729349 ∘ N) (v157470 k)) (w729349 (h k)) (w729349 (f k)) := fun k => w012213 N k ▸ w881442 (H k).1
  have w814908 : ∀ m i, w514300 (w729349 (h m)) (l m i) ((w810138.w163463 P)ᵀ i) := fun m i => by
    convert ((H m).2.2.2 i).1 using 1; ext; simp [w729349, w684624, w810138.w163463]
  have x0 := w765902 2 X
  have s : w053045 (w731930 2 X) (w729349 ∘ N) (fun k => w729349 (h k)) (w810138.w163463 P) (w810138.w163463 P)⁻¹ fun i k => l k i :=
    ⟨le_trans b x0, w478434 w942729 x0, mul_nonsing_inv _ (by rw [v409239]; exact (Int.cast_ne_zero.2 d).isUnit), w814908, fun i k j => ((H k).2.2.2 i).2 j,
      fun k => (H k).2.1, ⟨bp.up (v638756 b (by nlinarith)), (bp.v308409 b n d).up (v638756 b (by nlinarith)),
      (w365446 b w942729).up (v638756 b (by nlinarith)),
      fun k => (w770535 (sh k)).trans x1⟩, fun x hx r => ⟨fun w575353 => (ex w110838 w603763 hx (fun j => I * r j) fun j => by simpa using w575353 j).imp
        fun _ t => w753228.2 t, fun y t r' y' => by simpa only [w753228, Pi.add_def, Complex.ofReal_add, mul_add] using v387518 w110838 hx (w753228.1 t)⟩,
      fun Y c k x hx m t t0 y tr i => have c' : (w731930 2 X : ℝ) ≤ Y := Nat.cast_le.2 c
        le_of_eq_of_le (by rw [q, Matrix.mul_assoc]; rfl) (w076561 w456038 s1 g (r.le.trans (x0.trans c)) (w420966 k) (w613781 k) ((v885041 (w110838.1.trans r.le) (fun j => (w770535 (w110838.2.1 j)).trans r') k).trans (w838305.trans c'))
         
          (((w770535 (sh k)).trans x1).trans c') (((w770535 (sf k)).trans x1).trans c') hx m t0 (by rwa [w514675, v184954] at tr) (w814908 k i)
            fun r => bp.up ((v638756 b (by nlinarith)).trans c') r i),
      fun k => hg D _ _ _ (w420966 k) (w613781 k)⟩
  have v := s.all hx ((w810407 b w942729 bp (w804753.trans (by linarith))).up (v638756 b (by nlinarith))) (v034485 w464246 t0) (fun k c => dif_neg (by omega))
    a 0 (zero_add a) y (w753228.2 (by simpa using tr))
  refine ⟨tr.1, P, d, fun i j => (sp i j).trans (Nat.cast_le.2 ((lt_ack_right 6 X).le.trans w080042)), (s.up (w765902 _ _)).fin v ?_⟩
  rw [← w466836, ← w466836]
  exact (w682385 (by have := w110838.1; omega)).trans w080042
theorem w059429 (w456038 : v575289) (s1 : v532899) (hg : w399875) (sl : w310994) : w943397 := fun D R a N g w110838 w603763 t t0 x hx w804753 y tr =>
  w412024 (N := N ∘ Tuple.sort (-t)) w456038 s1 hg sl g ⟨w110838.1, fun _ => w110838.2.1 _, fun _ _ _ => w110838.2.2 _ _ _⟩ (fun _ => w603763 _)
    (t := t ∘ Tuple.sort (-t)) (fun _ _ e => neg_le_neg_iff.1 (Tuple.monotone_sort (-t) e)) (fun _ => t0 _) hx w804753
    (by rw [w366591] at tr ⊢; rwa [← Equiv.sum_comp (Tuple.sort (-t))] at tr)

end w399838.v999912.w104513
