module

public import P.M70655
public import P.M89896
public import P.M08489

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w114273
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset w656522} {j : ℕ} {L : ℝ}

private theorem w730559 (Y : v973332 w656522) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : w731238 I j) :
    (g • ω).w501155 Y = (g • ω').w501155 Y ↔ ω.w501155 Y = ω'.w501155 Y := by
  rw [w731238.w817483, w731238.w817483]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem w636914 (h : I ⊆ J) (h' : I' ⊆ J) (w513829 : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → w142571 w656522} {x' : w142571 w656522} (hx : ∀ i, (x i).w892331 I) (hx' : x'.w892331 I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : w731238 J j) :
    w459037 (w637552 x I E j) x' I' j q (g • a.v163401 h, g' • a.v163401 h') (g • b.v163401 h, g' • b.v163401 h') ↔
      w637552 (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => w731238.w803393 h h' w513829 (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((w730559 ..).and (w730559 ..)).trans
      ((w731238.w492758 h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem w503095 {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have w186242 : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have w911673 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem w569753 (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : w057328 E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : w142571 w656522, v349236 (I ∪ I') E x → v349236 (I ∪ I') E x' →
      x.w892331 I → x'.w892331 I' → w514920 (x.add x') (I ∪ I') j ≤ w514920 x I j + w514920 x' I' j ∧
        w514920 x I j + w514920 x' I' j ≤ w514920 (x.add x') (I ∪ I') j + K * (v489123 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := w777141 I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.v479103 (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : w142571 w656522} (hy : v349236 (I ∪ I') E y) := w117853 hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have w424931 (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have w833458 (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have w081924 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ v489123 j / 2 := by have := w837667 j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (v489123 j * (j + 1)) =
      v489123 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.w953085]
    ring
  simp only [hsum (w535423 hx hx'), hsum hx, hsum hx', hK, w081924, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (w833458 α).1 (w424931 α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((w833458 α).2.trans ?_) (w424931 α)) hw⟩
  gcongr
  exact le_abs_self C

theorem w053928 [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → w142571 w656522} {x' : w142571 w656522}
    (hx : ∀ i, v349236 (I ∪ I') E (x i)) (hx' : v349236 (I ∪ I') E x') (h : ∀ i, (x i).w892331 I) (h' : x'.w892331 I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : v479324 ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → w683969 C.φ j L →
      |(C.v494687 (w637552 (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - w514920 ((x i).add x') (I ∪ I') j) -
        C.v494687 (w637552 x I E j) fun i => β i - w514920 (x i) I j + L * (w156585 (I ∪ I') j - w156585 I j)| ≤
      L * (2 / 2 ^ j) + K * (v489123 j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := w481693 hx'.2.2.1
  obtain ⟨K, hK, w119982⟩ := w569753 hd he
  obtain ⟨c, hc⟩ := w620536 (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.v479103 _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (v176951 I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, w725415⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have w187398 : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have w515718 : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := w731238.v221347 hj'
  have := w731238.v221347 w187398
  have := w731238.v221347 w515718
  have hw := w837667 j
  have w909033 := w725415 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le w909033.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (w909033.1.trans w909033.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset w656522) [Nonempty (w731238 I j)] : (0 : ℝ) < Fintype.card (w731238 I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨w888618, w168975⟩ := w503095 hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← w156585, ← w156585, ← w156585] at w888618 w168975
  have w132612 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have w496657 : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have w556062 : Y * v489123 j * Real.log m ≤ Y * c * (v489123 j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left w496657 (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.w522996 he hL) w132612
  have hbase := mul_le_mul_of_nonneg_right (hC.w648878 he) w132612
  have w297169 := mul_le_mul_of_nonneg_left w888618 hL.le
  have w904299 := mul_le_mul_of_nonneg_left w168975 hL.le
  have hτ := fun c => w636914 subset_union_left subset_union_right subset_rfl he.v585129 h h' (g c).1 (g c).2
  have ht' (a b) (hab : w459037 (w637552 x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have w800715 := C.w983495 _ hτ ht' hlo (fun p => by convert (w725415 p.1 p.2).1)
    fun i => β i - w514920 ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have w324326 := C.w135826 _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (w725415 p.1 p.2).2)
    fun i => β i - w514920 ((x i).add x') (I ∪ I') j - C.φ.g (w076362 E) * Real.log m
  obtain ⟨γ, hγ, w591162, w884442⟩ := C.w898391 (w637552 x I E j) hC he hL hx'.1 hx'.2.2 w515718
  simp only [sub_add_cancel, hγ, hC.w838554 he hL] at w800715 w324326
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (v489123 j * (j + 1)) := by positivity
  have w694113 : 0 ≤ Y * c * (v489123 j * (j + 1)) := by positivity
  have w033666 : 0 ≤ Y ^ 2 * Real.log (Fintype.card (v176951 I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨w324326.trans (C.w868780 _ (by linarith) fun i => ?_),
    (C.w868780 _ (by linarith) fun i => ?_).trans (add_le_add_left w800715 _)⟩
  · linarith [(w119982 j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(w119982 j hj' _ _ (hx i) hx' (h i) h').1]

end w357961.v174784.w114273
