module

public import P.M03889
public import P.M89696

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066

variable {I : Finset w656522} {x : w142571 w656522} {j : ℕ}

theorem w925731 (Y : v973332 w656522) : 0 ≤ w856124 Y I j := Real.log_natCast_nonneg _

theorem w202377 (Y : v973332 w656522) : w856124 Y I j ≤ 2 ^ j * Real.log (Fintype.card (v176951 I)) := by
  classical
  have h : #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j)) ≤ Fintype.card (v176951 I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (v176951 I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (v176951 I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', w856124]
  rcases Nat.eq_zero_or_pos #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem w005667 {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def v675756 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : v879065 (Fin (N i)) :=
  w536946 (Fin (N i)) (fun α => if α ≤ i then e α * v489123 j else 0)
    (-(e i * v489123 j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem w730738 (hx : w338030 I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : w731238 I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (v176951 I))) ∧
      (w928243 I j x).w671985 ((v879065.v361912 (v675756 e N j)).v663963 f) ∧ (v879065.v425603 _).w671985 ((v879065.v361912 (v675756 0 N j)).v663963 f) := by
  obtain ⟨n, e, he, h0, hE⟩ := w481693 fun e (he : e ∈ w162415 x) => w007551 he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → v973332 w656522 := Fin.snoc (fun α => x (e α)) ⊤
  have w776505 : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have w107008 : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have w597482 : Y 0 = ⊥ := (w776505 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact w107008 ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [w776505, w776505]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := w911203 hj Y hY (w597482 ▸ bot_le) w107008
  have det : ∀ e', w725573 ((v879065.v361912 (v675756 e' N j)).v663963 f) fun ω l => f ω l.1 := fun e' =>
    (w725573.v361912 fun i => w749246 _ _ _).v663963 f
  have word : ∀ {e' ω ω'}, (∀ l, ((v879065.v361912 (v675756 e' N j)).v663963 f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : w162415 x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : w162415 x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((v879065.v361912 (v675756 e N j)).v663963 f).d ⟨i, some α⟩ = (w928243 I j x).d (some u) := fun u α i hα hi => by
    simp only [v879065.v663963, v879065.v361912, v675756, w536946, w928243, w936871, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, w597003 (w451212 _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    w597003 (w725573.v425603 _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, w202377 (I := I) (j := j) (Y i.castSucc), w925731 (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.w501155 (x u) = ω'.w501155 (x u)
      rw [← hα, ← w776505]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -w514920 x I j = ∑ i, -(e i * v489123 j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [w117853 hx.1.1 e he h0 (hE.symm ▸ w034672 hx.1.1)]
    simp only [← w776505, Fintype.card_fin, hN]
    rw [← w005667 e h0 (fun i => w856124 (Y i) I j) (by rw [w107008, w874901]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [v879065.v425603, v879065.v663963, v879065.v361912, v675756, w536946]

private theorem w190705 {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * v489123 j else 0) ∈ Set.Icc 0 (e i * v489123 j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (w529570 j).le, mul_le_mul_of_nonneg_right (he h) (w529570 j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (w529570 j).le⟩

private theorem w268364 (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (w681963 : Monotone e') (w918091 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (v908891 s (v879065.v361912 (v675756 e N j)) (v879065.v361912 (v675756 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (w942891 F hs.le hG (fun i => w749246 _ _ _) fun i => w749246 _ _ _).trans
    (prod_le_prod₀ (fun i _ => w930260.w068577 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (w253568 F (mul_nonneg (h0 i) (w529570 j).le) (mul_nonneg (w918091 i) (w529570 j).le)
    (w190705 he h0 j i) (w190705 w681963 w918091 j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, w849464]
  field_simp
  ring

private theorem w793669 (F : Flat) (hx : w338030 I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (v908891 s (v879065.v425603 _) (w928243 I j x)).ex F G ≤ B ∧ (v908891 s (w928243 I j x) (v879065.v425603 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := w730738 hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (v176951 I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (w731238.v221347 hj).map f
  constructor
  · refine (w930260.w671985.w222813 F (w264072 h₂ h₁) hG).trans ?_
    rw [w186950]
    simpa using w268364 F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (w930260.w671985.w222813 F (w264072 h₁ h₂) hG).trans ?_
    rw [w186950]
    simpa using w268364 F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem w024411 (F : Flat) {x y : w142571 w656522} (hx : w338030 I x) (hy : w338030 I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (v908891 s (w928243 I j y) (w928243 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := w793669 F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := w793669 F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := w930260.w671985.w222813 F (w104303 (s / 2) (s / 2) (w928243 I j y) (w928243 I j x)) hs
  rw [add_halves, w930260.w354129, w189544] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (w930260.w068577 _ _ _) ((w930260.w068577 _ _ _).trans (hB j hj).1))

end w357961.v174784.w765066
