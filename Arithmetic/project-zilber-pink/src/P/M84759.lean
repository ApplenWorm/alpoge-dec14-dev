module

public import P.M03889
public import P.M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066

variable {I : Finset w656522} {x : w142571 w656522} {j : ℕ}

theorem w202377 (Y : v973332 w656522) : w856124 Y I j ≤ 2 ^ j * Real.log (Fintype.card (v176951 I)) := by
  have hc : (univ.image (w731238.w501155 (I := I) (j := j) Y)).card ≤ Fintype.card (v176951 I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (v176951 I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [w856124, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (w731238.w501155 (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem w005667 {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def v675756 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : v879065 (Fin (N i)) :=
  w536946 (Fin (N i)) (fun α => if α ≤ i then e α * v489123 j else 0)
    (-(e i * v489123 j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem w730738 (hx : w338030 I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : w731238 I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (v176951 I))) ∧
      (w928243 I j x).w671985 ((v879065.v361912 (v675756 e N j)).v663963 f) ∧
      (v879065.v425603 _).w671985 ((v879065.v361912 (v675756 0 N j)).v663963 f) := by
  obtain ⟨n, e, he, he0, hE⟩ := w481693 fun _ => w007551 (x := x)
  have hP : x.v818032 := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → v973332 w656522 := Fin.snoc (x ∘ e) ⊤
  have w776505 : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have w556062 : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [w776505, w776505]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have w597482 : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, w776505, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := w911203 hj Y w556062 (w597482 ▸ bot_le) (by simp [Y])
  have w702370 : ∀ Z : v973332 w656522, 0 ≤ w856124 Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, w597003 (w451212 I j x (w162415 x))
    ((w725573.v361912 fun i => w749246 _ _ _).v663963 f) ?_ ?_ ?_, w597003 (w725573.v425603 _)
    ((w725573.v361912 fun i => w749246 _ _ _).v663963 f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [w702370 (Y i.succ), w202377 (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [v879065.v663963, v879065.v361912, v675756, w536946, w928243, w936871]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show w731238.w501155 _ β = w731238.w501155 _ β'
    rw [← w776505]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [v879065.v663963, v879065.v361912, v675756, w536946, w928243, w936871, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := w005667 e he0 (fun m => w856124 (Y m) I j) (by simp [Y, w874901])
    simp only [w776505] at hs
    show -w514920 x I j ≤ ∑ i, -(e i * v489123 j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [w117853 hP e he he0 (hE ▸ w034672 hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, w776505]; ring)
  · simp [v879065.v663963, v879065.v361912, v675756, w536946, v879065.v425603]

private theorem w190705 {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * v489123 j else 0) ∈ Set.Icc 0 (e i * v489123 j) := by
  have hw := (w529570 j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

private theorem w268364 (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (w681963 : Monotone e')
    (w918091 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (v908891 s (v879065.v361912 (v675756 e N j)) (v879065.v361912 (v675756 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (w942891 F hs.le hG (fun i => w749246 _ _ _) fun i => w749246 _ _ _).trans
    (prod_le_prod₀ (fun i _ => w930260.w068577 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (w529570 j).le
  refine (w253568 F (mul_nonneg (h0 i) hw) (mul_nonneg (w918091 i) hw) (w190705 he h0 j i)
    (w190705 w681963 w918091 j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * v489123 j - e i * v489123 j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, w849464]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

private theorem w793669 (F : Flat) (hx : w338030 I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (v908891 s (v879065.v425603 _) (w928243 I j x)).ex F G ≤ B ∧
      (v908891 s (w928243 I j x) (v879065.v425603 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := w730738 hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (v176951 I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := w731238.v221347 hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((w264072 hq hp).w222813 F hG).trans ((w186950 F f _ _).trans_le ?_)
    exact (w268364 F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((w264072 hp hq).w222813 F hG).trans ((w186950 F f _ _).trans_le ?_)
    exact (w268364 F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

theorem w024411 (F : Flat) {x y : w142571 w656522} (hx : w338030 I x) (hy : w338030 I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (v908891 s (w928243 I j y) (w928243 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := w793669 F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := w793669 F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := w104303 (s / 2) (s / 2) (w928243 I j y) (w928243 I j x)
  rw [add_halves] at h
  refine (h.w222813 F hs).trans ?_
  rw [w930260.w354129, w189544]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (w930260.w068577 _ _ _)
    ((w930260.w068577 _ _ _).trans (hB j hj).1)

end w357961.v174784.w765066
