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
  simp only [w731238.w817483, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

private theorem w636914 (h : I ⊆ J) (h' : I' ⊆ J) (w513829 : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → w142571 w656522} {x' : w142571 w656522} (hx : ∀ i, (x i).w892331 I) (hx' : x'.w892331 I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : w731238 J j) :
    w459037 (w637552 x I E j) x' I' j q (g • a.v163401 h, g' • a.v163401 h') (g • b.v163401 h, g' • b.v163401 h') ↔
      w637552 (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => w731238.w803393 h h' w513829
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      fun e => Prod.ext_iff.1 (congrArg (fun ω => (g • ω.v163401 h, g' • ω.v163401 h')) e)⟩
  · have ht : 0 < (t : ℝ) := hE t t.2
    show ((g • a.v163401 h).w501155 (x i t) = (g • b.v163401 h).w501155 (x i t) ∧
        (g' • a.v163401 h').w501155 (x' t) = (g' • b.v163401 h').w501155 (x' t)) ↔
      a.w501155 ((x i).add x' t) = b.w501155 ((x i).add x' t)
    rw [w730559, w730559, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      w731238.w492758 h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem w503095 {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := one_div_pos.2 (by linarith)
  have w961853 : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo : 0 < lo * B := (mul_pos (mul_pos w961853 hm) hA).trans_le h1
  have w573381 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ w961853]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu)]
  have l1 := Real.one_sub_inv_le_log_of_pos w961853
  have w079641 := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (mul_pos (mul_pos w961853 hm) hA) h1
  have a2 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by rintro rfl; simp at hlo) hB.ne', Real.log_mul (mul_pos w961853 hm).ne' hA.ne',
    Real.log_mul w961853.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (mul_pos hw0 hm).ne' hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  have e2 : (2 : ℝ) / k = 2 * (1 / k) := by ring
  constructor <;> linarith

private theorem w569753 (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : w057328 E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : w142571 w656522, v349236 (I ∪ I') E x →
      v349236 (I ∪ I') E x' → x.w892331 I → x'.w892331 I' →
        w514920 (x.add x') (I ∪ I') j ≤ w514920 x I j + w514920 x' I' j ∧
        w514920 x I j + w514920 x' I' j ≤ w514920 (x.add x') (I ∪ I') j + K * (v489123 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := w777141 I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.v479103 (Fin.last n); positivity,
    fun j hj x x' hx hx' hxI w738173 => ?_⟩
  have hS (y) (hy : v349236 (I ∪ I') E y) :=
    w117853 hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) : 0 < e α.succ := (he.v479103 _).trans_lt (hs α)
  have := w837667 j
  have w081924 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have w106962 (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (w738173.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (w535423 hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, w081924 α]
    exact mul_le_mul_of_nonneg_left (w106962 α).1 (sub_nonneg.2 (hs α).le)
  · have h3 : e (Fin.last n) * |C| / 2 * (v489123 j * (j + 1)) =
        v489123 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
      rw [← sum_mul, he.w953085]; ring
    rw [h3, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, w081924 α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(w106962 α).2]

theorem w053928 [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → w142571 w656522}
    {x' : w142571 w656522} (hx : ∀ i, v349236 (I ∪ I') E (x i)) (hx' : v349236 (I ∪ I') E x')
    (h : ∀ i, (x i).w892331 I) (h' : x'.w892331 I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : v479324 ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      w683969 C.φ j L →
      |(C.v494687 (w637552 (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - w514920 ((x i).add x') (I ∪ I') j) -
        C.v494687 (w637552 x I E j) fun i => β i - w514920 (x i) I j + L * (w156585 (I ∪ I') j - w156585 I j)| ≤
      L * (2 / 2 ^ j) + K * (v489123 j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := w481693 hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := w569753 hd he
  obtain ⟨c, hc⟩ := w620536 subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * Real.log (Fintype.card (v176951 I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have w515718 := (card_le_card subset_union_right).trans hj'
  haveI := w731238.v221347 ((card_le_card subset_union_left).trans hj')
  haveI := w731238.v221347 w515718
  haveI := w731238.v221347 hj'
  obtain ⟨m, lo, hi, g, w971163, w618577, h1, h2, w810971⟩ := hc j hj
  have hc0 := w810971 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := w971163.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  let τ := fun c (ω : w731238 (I ∪ I') j) =>
    ((g c).1 • ω.v163401 subset_union_left, (g c).2 • ω.v163401 subset_union_right)
  have hτ := fun c =>
    w636914 subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, w428444, w493694⟩ := C.w898391 (w637552 x I E j) hC he hL hx'.1 hx'.2.2 w515718
  have lc := w503095 (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast w971163.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have w496657 : Real.log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 w618577)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c), (by positivity : (0 : ℝ) ≤ c)]
  have hY := he.v479103 (Fin.last n)
  have := w837667 j
  have := Real.log_natCast_nonneg (Fintype.card (v176951 I'))
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.w135826 τ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (w810971 a a').2)
      (fun i => β i - w514920 ((x i).add x') (I ∪ I') j - L * Real.log m)
    simp only [hC.w838554 he hL, sub_add_cancel, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.w868780 _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.w648878 he) w496657 (Real.log_natCast_nonneg m) (by positivity)
    simp only [w156585] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have w807418 := C.w983495 τ hτ (fun _ _ => Prod.ext_iff.2) w971163
      (fun ⟨a, a'⟩ => by convert (w810971 a a').1)
      (fun i => β i - w514920 (x i) I j + L * (w156585 (I ∪ I') j - w156585 I j) - γ - L * Real.log lo)
    simp only [hC.w838554 he hL, sub_add_cancel, hγ] at w807418
    refine sub_le_iff_le_add'.2 (w807418.trans (C.w868780 _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.w522996 he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (v489123 j * (j + 1)) + e (Fin.last n) ^ 2 * Real.log (Fintype.card (v176951 I')) / L :=
      by positivity
    simp only [w156585] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left w496657 (by positivity : 0 ≤ e (Fin.last n) * v489123 j)]

end w357961.v174784.w114273
