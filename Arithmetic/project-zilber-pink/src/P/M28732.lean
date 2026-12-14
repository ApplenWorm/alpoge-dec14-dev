import P.M00159
import P.M97268
import P.M51058
import P.M14935
import P.M14486

set_option autoImplicit false
noncomputable section
namespace w399838.B
open Matrix w581521 w581521.L
open w174642 (v748001)
open w174642.B (w258383 w982633 w566162 w884941 w573169 w384556 w689435 w030402 w922917)
open w810138 (w300491 v460876 w613553 w040329 toR w163463 w238469 w550940 w890549)
open w299695 (w524132 E Le)
open w926680 (w770535 w576462)
variable {D : w063846} {g m R : ℕ} (c : v748001 D.L D.y₀ g m) {y v : w295602 D.n ℝ} {σ : w300491 g}
section
variable (K : Type) [Field K] [CharZero K]
def w589363 : w427199 D.n K := of fun i j => ((c.ρ i * c.ρ j).trace : ℚ)
def v407895 : w427199 D.n K := (w825663 D.L K)⁻¹ * w589363 c K
variable {K}
theorem w742341 (x x' : w295602 D.n K) : x ⬝ᵥ w589363 c K *ᵥ x' = (w258383 K c x * w258383 K c x').trace := by
  rw [w174642.B.w698773, w174642.B.w698773, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, Finset.mul_sum, w589363,
    of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (c.ρ i).map (Rat.cast : ℚ → K) * (c.ρ j).map Rat.cast = (c.ρ i * c.ρ j).map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom K)).symm, show ((c.ρ i * c.ρ j).map (Rat.cast : ℚ → K)).trace = ((c.ρ i * c.ρ j).trace : ℚ) from
    (AddMonoidHom.map_trace (Rat.castHom K) _).symm]
  ring
theorem w710061 : (w589363 c K)ᵀ = w589363 c K := Matrix.ext fun i j => congrArg Rat.cast (trace_mul_comm _ _)
theorem w566642 (x : w295602 D.n K) : (ad D.L K x)ᵀ * w589363 c K = -(w589363 c K * ad D.L K x) := w307637 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w742341, w742341, w566162, w566162,
    sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (w258383 K c u) (w258383 K c v)]
theorem w689656 : w825663 D.L K * v407895 c K = w589363 c K := mul_nonsing_inv_cancel_left _ _ (w084195 D.mem).isUnit
theorem w510924 {A B : w427199 D.n K} (h : w825663 D.L K * A = w825663 D.L K * B) : A = B :=
  ((isUnit_iff_isUnit_det _).2 (w084195 D.mem).isUnit).mul_left_cancel h
theorem w647771 (x : w295602 D.n K) : v407895 c K * ad D.L K x = ad D.L K x * v407895 c K := w510924 (by
  linear_combination (norm := noncomm_ring) w689656 (K := K) c * ad D.L K x + w566642 c x - w003932 (L := D.L) x * v407895 c K +
    (ad D.L K x)ᵀ * w689656 (K := K) c)
theorem w295910 {e : w427199 D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) (x : w295602 D.n K) : ad D.L K (e *ᵥ x) = e * ad D.L K x :=
  mulVec_injective (funext fun z => by
    change _ *ᵥ z = _ *ᵥ z
    rw [w605519, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, w605519 z, mulVec_neg, neg_neg])
theorem w249555 {e : w427199 D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) : eᵀ * w825663 D.L K = w825663 D.L K * e := w307637 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, w891079, w891079, w295910 h, w295910 h, h, mul_assoc]
end
theorem w023159 : w343542 (v407895 c ℚ) = v407895 c ℝ := w510924 (by
  rw [w689656, show w825663 D.L ℝ = w343542 (w825663 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← w932100, w689656]; rfl)
theorem w059712 (y : w295602 D.n ℝ) : (v407895 c ℝ)ᵀ * w814766 D.L y = w814766 D.L y * v407895 c ℝ := by
  rw [w814766, w178655]
  linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -w249555 (w647771 (K := ℝ) c) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) -
    (2 : ℝ) • (w825663 D.L ℝ * (w647771 c y * ad D.L ℝ y + ad D.L ℝ y * w647771 c y))
theorem w147264 (h : y ∈ D.X) (v : w295602 D.n ℝ) : v ⬝ᵥ (w814766 D.L y * v407895 c ℝ) *ᵥ v = -(w258383 ℝ c (w178655 D.L y *ᵥ v) * w258383 ℝ c v).trace := by
  rw [w814766, ← w220697 (w915505 h), neg_mul, mul_assoc, w689656, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose, w742341]
open scoped MatrixOrder in
theorem w902978 {ι : Type} [Fintype ι] [DecidableEq ι] {P N : Matrix ι ι ℝ} (p : P.PosSemidef) (n : N.PosSemidef) : 0 ≤ (N * P).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (p.mul_mul_conjTranspose_same A).trace_nonneg
theorem w320835 (v : w295602 D.n ℝ) : w238469 (w258383 ℝ c v) := by simpa using w174642.U.v657442 (c := c) w890549 v 0
theorem w440946 (h : y ∈ D.X) (o : c.w878349 σ y) : (w814766 D.L y * v407895 c ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, show (w814766 D.L y)ᵀ = _ from (w396750 (w915505 h)).1, w059712]
  have p := ((w550940 g).1 σ o.1.1).2.2.1
  have := w902978 p.inv.transpose.posSemidef (p.posSemidef.conjTranspose_mul_mul_same (w258383 ℝ c v))
  rw [mul_assoc _ _ (w258383 ℝ c v), mul_assoc, conjTranspose_eq_transpose_of_trivial, w810138.w645496.T.v179057 w550940 o.1.1 (w320835 c v),
    w174642.U.w456816 w550940 o, neg_mul, trace_neg] at this
  rwa [star_trivial, w147264 c h]
theorem w041866 (b : w524132 R) (h : g ≤ R) : Fintype.card (w613553 g) ≤ E 1 R := w299695.w938564 b (by
  simpa using (Le.add (.v570375 h) (.v570375 h) : Le 99 R _))
theorem w023567.v159054 {ι : Type} [Fintype ι] {j : ℕ} {A : Matrix ι ι ℚ} (b : w524132 R) (l : Fintype.card ι ≤ R) (h : w023567 j R A) :
    w276613 (j + 3) R A.trace := w276613.v078602 b (.v570375 l) fun i => h i i
variable {c}
theorem w138385 (lin : w013658) (n : w623087 D R) (s : w781627 c R) : w023567 11 (E 2 R) (v407895 c ℚ) := by
  obtain ⟨b, ⟨n1, w570428⟩, -⟩ := n
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  have k : ∀ i, w023567 0 R ((D.L.c i).map (Int.cast : ℤ → ℚ)) := fun i x y => .v570375 (w592996 (w570428 i x y) (lt_of_lt_of_le (by norm_num) b)) le_rfl
  obtain ⟨G, g1, g2⟩ := lin _ _ (E 1 R) (w825663 D.L ℚ) (b.E 1) (w299695.w718892 1 l) (w299695.w718892 1 l) fun i j => by
    convert w276613.v791119 (k := 0) b (((k i).mul b l (k j)).v159054 b l) using 1
    simp [w825663, trace, mul_apply]
  have u := (w084195 (R := ℚ) D.mem).isUnit
  rw [w299695.w579519] at g2
  rw [v407895, inv_eq_left_inv (B := G) (w510924 (by rw [← mul_assoc, g1, mul_one]))]
  have r : ∀ i, w023567 0 (E 2 R) (c.ρ i) := fun i x y => .v570375 (s.2.2.1 i x y) (w299695.w633640 _ _)
  exact w023567.mul (b.E 2) (w299695.w718892 2 l) (fun i j => .v570375 (g2 i j) le_rfl) fun i j =>
    ((r i).mul (b.E 2) (w299695.up (w041866 b s.1)) (r j)).v159054 (b.E 2) (w299695.up (w041866 b s.1))
theorem w530703 (b : w524132 R) (h : g ≤ R) {A : v460876 g ℚ} (a : ∀ i j, w384056 R (A i j)) : w926680.w806956 (E 2 R) A :=
  ⟨∏ p : w613553 g × w613553 g, (A p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, (Finset.prod_le_pow_card _ _ R fun p _ => (a _ _).2).trans
    (w299695.v791119 b (by
      rw [Finset.card_univ, Fintype.card_prod]
      exact Le.pow (.v570375 (w299695.w633640 _ _)) (.mul (.v570375 (w041866 b h)) (.v570375 (w041866 b h))))),
    fun i j => Finset.dvd_prod_of_mem (fun p : w613553 g × w613553 g => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩

theorem w026007 : w359537 := fun lin D g m c R n s q τ q0 bal w384715 => by
  have b := n.1
  have w583709 := b.E 2
  have w079641 := w299695.up (k := 2) (w041866 b s.1)
  choose d d0 d1 d2 using fun k => w530703 b s.1 (s.2.2.2 k)
  choose Z w512847 using fun k => w926680.T.clear (d2 k)
  have w283547 : ∀ k, w163463 (Z k) = w982633 ℝ c (Pi.single k (d k)) := fun k => by
    rw [← w810138.w645496.T.w351777, show w810138.v886128 (Z k) = _ from w512847 k, w810138.w645496.T.w310661, w982633, Fintype.linearCombination_apply_single, Rat.cast_natCast]
    rfl
  refine ⟨_, le_rfl, ⟨⟨by simp, rfl, fun x => by simp, fun y hy => by rwa [show Matrix.map _ _ = _ from w261683, one_mulVec]⟩, mul_one _,
    ⟨1, one_pos, le_trans (by norm_num) (b.E 3), fun i j => by rw [one_apply]; split_ifs <;> simp⟩,
    fun k => (w530703 b s.1 (s.2.2.1 k)).imp fun _ h => ⟨h.1, w299695.up h.2.1, h.2.2⟩, by exact_mod_cast q0⟩,
    fun x x' _ _ => ⟨w320835 c x, (w566162 c x x').symm⟩, ⟨w982633 ℝ c c.t, Set.range Z, ?_, ?_, fun y hy => ⟨(w384715 y hy.1).1.1, (w384715 y hy.1).2⟩⟩,
    fun y hy v _ => ⟨fun p => by rw [w926680.R.w906007 hy.1 p, Rat.cast_natCast]; exact bal y hy.1 v p, fun e => ?_⟩⟩
  · rw [← Finset.univ_sum_single c.t, map_sum]
    refine sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (c.t k / d k) (Submodule.subset_span ⟨_, ⟨k, rfl⟩, w283547 k⟩))
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 k).ne')]
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, w926680.R.w917554.1 (by simpa [w283547] using w174642.U.v657442 (c := c) w890549 0 _), ?_, fun x _ => by rw [w283547]; exact w384556 c _ x⟩
    · have a : w023567 1 (E 2 R) (w810138.v886128 (Z k)) := (show w810138.v886128 (Z k) = _ from w512847 k) ▸ w023567.smul (.v570375 (B := d k) ⟨by simp, d0 k⟩ (d1 k))
        fun i j => .v570375 (s.2.2.2 k i j) (w299695.w633640 _ _)
      have j : w023567 1 (E 2 R) (J (Fin g) ℚ) := by
        rintro (i | i) (j | j)
        exacts [w276613.v947633 False .v122109, (w023567.v122109 i j).v480196, w023567.v122109 i j, w276613.v947633 False .v122109]
      have := (neg_le_abs _).trans (w062816 (w276613.v791119 b ((((j.mul w583709 w079641 fun x y => a y x).mul w583709 w079641 j.mono).mul w583709 w079641 a.mono).v159054 w583709 w079641)))
      rw [← Int.cast_le (R := ℚ), w576462, Int.cast_neg, ← w810138.w645496.T.w340817, w810138.w645496.T.w231131, w810138.w645496.T.w231131, w810138.w645496.T.w231131,
        w810138.w645496.T.w851439, Int.cast_natCast]
      exact this
    · rintro _ ⟨k', rfl⟩
      exact w926680.R.w776408 (by rw [w810138.w645496.T.w798397, w810138.w645496.T.w798397, w283547, w283547]; exact w689435 c _ _)
  · have p := w396750 (w915505 hy.1)
    have := w926680.R.w058865 p (w440946 c hy.1 (w384715 y hy.1)) v
    rw [w147264 c hy.1, w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero, ← sq,
      nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit, ← w023159,
      show (w343542 (v407895 c ℚ)).trace = ((v407895 c ℚ).trace : ℚ) from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_abs_self _).trans (w062816 (w276613.v791119 b
      ((w138385 lin n s).v159054 w583709 (w299695.w718892 2 (by simpa using n.2.1.1)))))) (w926680.R.w477217 hy.1 v))

end w399838.B
