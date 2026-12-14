module
public import P.M09698
public import P.M50558
public import P.M01786
public import P.M11065
public import P.M50305
public import P.M01095
public import P.M51302
public import P.M90789
public import P.M61922
public import P.M94218

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w798474

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {w : w883580.w178017}

theorem w198258 {sc : w816080} {κ m : ℕ} (hm1 : 1 ≤ m) {q : w536022 κ m → ℕ} [∀ α, NeZero (q α)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) a) (X : ∀ α, w131897 → ZMod (q α)) (hX : ∀ α, w369767 (X α))
    (wt : w536022 κ m → ℝ≥0) (hwt : ∀ α, (wt α : ℝ) ≤ m) {τ' : ℝ} (hτ : sc.τ ≤ τ') (hτ1 : 2 * τ' ≤ 1)
    (hN : (Fintype.card (w536022 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2) (w763151 : (m : ℝ) ≤ sc.G)
    (w049095 : (m : ℝ) * sc.e ≤ 1) :
    sc.ω.w953472 ((Fintype.card (w536022 κ m) + 1) * sc.e) fun P =>
      ∀ E' : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n), (∀ α, w239044 τ' (E' α) (w136914 (X α))) →
        dist (w.A.w420401 P (w381257 Finset.univ fun α => wt α • (J α).Y (X α)))
          (w381257 Finset.univ fun α => wt α • w.v439092 P sc.n a (E' α)) ≤
        20 * (Fintype.card (w536022 κ m) + 1) * (m * sc.e) + sc.e +
          Fintype.card (w536022 κ m) * (m * (sc.e + 4 * w001460 (2 * τ') sc.T)) := by
  classical
  set N := Fintype.card (w536022 κ m) with w902749
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.w654244]; norm_num)
  have hY : 1 ≤ sc.Y := by
    have h1 := (sc.w694196 P₀ hP₀).2
    have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.w899016 P₀ hP₀
    linarith
  have hq : ∀ α, ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q α ≤ sc.τ := by
    intro α P hP
    have w480655 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w134757 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by linarith) (sc.w694196 P hP).2 _
    have h2 := (J α).hat
    rw [div_le_iff₀ w480655]
    have : 0 ≤ sc.Y ^ sc.n := by positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have w134757 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
    have h1 := Real.log_le_log (by linarith) (sc.w694196 P hP).2
    have h2 := sc.w746105
    have h3 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have w236632 : ∀ α, ∃ J' : w.w223076 sc.ω (q α) sc.n a sc.G sc.G (sc.e + 4 * w001460 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    (J α).tow223076.w124723 w (J α).w321324 (J α).le_one hτ hτ1 (hq α) hh
  choose J' hJ' using w236632
  have w599502 := sc.ω.w600634 Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 τ' E (w136914 (X α)) →
      dist (w.A.w420401 P ((J α).Y (X α))) (w.v439092 P sc.n a E) ≤ sc.e + 4 * w001460 (2 * τ') sc.T)
    (fun α _ => by
      have h := (J' α).names (X α) (hX α)
      rw [hJ' α] at h
      exact h)
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he0 := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := by
    refine sc.w174030.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have w293533 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have happ : ∀ α ∈ (Finset.univ : Finset (w536022 κ m)),
      w.v090508 (wt α • (J α).Y (X α)) (m * sc.G) (m * sc.G) (m * sc.e) := by
    intro α _
    have h := w178017.v090508.smul (w := w) ((J α).approx (X α) (hX α)) (wt α)
    exact w178017.v090508.mono w h (mul_le_mul_of_nonneg_right (hwt α) (by linarith))
      (mul_le_mul_of_nonneg_right (hwt α) (by linarith)) (mul_le_mul_of_nonneg_right (hwt α) he0.le)
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 3 * sc.G ^ 2 := by push_cast; exact hN
  have hsum := w.w250156 Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
    (fun α => wt α • (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := m * sc.G) (B₀ := m * sc.G) (e₀ := m * sc.e)
    (e₁ := sc.e) (S := ((N + 1 : ℕ) : ℝ) * (m * sc.G + 2))
    (fun α _ => w889322.w671203 (wt α) (J α).tow223076.tow889322 (X α) (hX α)) happ (fun _ _ => le_rfl)
    (by nlinarith) (by nlinarith) (mul_pos (by linarith) he0) w049095 he0 rfl
    (w733105 (by push_cast; linarith) hN' w293533 w763151 w049095 (by linarith) he0 he1 sc.w659948)
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w599502 hsum.2) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w902749]
    linarith
  · rintro P _ ⟨hn, hs⟩ E' w745764
    simp only [one_smul] at hs
    calc dist (w.A.w420401 P (w381257 Finset.univ fun α => wt α • (J α).Y (X α)))
          (w381257 Finset.univ fun α => wt α • w.v439092 P sc.n a (E' α))
        ≤ dist (w.A.w420401 P (w381257 Finset.univ fun α => wt α • (J α).Y (X α)))
            (w381257 Finset.univ fun α => w.A.w420401 P (wt α • (J α).Y (X α))) +
          dist (w381257 Finset.univ fun α => w.A.w420401 P (wt α • (J α).Y (X α)))
            (w381257 Finset.univ fun α => wt α • w.v439092 P sc.n a (E' α)) := dist_triangle _ _ _
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ α, dist (w.A.w420401 P (wt α • (J α).Y (X α))) (wt α • w.v439092 P sc.n a (E' α)) :=
          add_le_add hs (w121177 _ _ _)
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ _α : w536022 κ m, (m : ℝ) * (sc.e + 4 * w001460 (2 * τ') sc.T) := by
          gcongr with α
          rw [w855056, w903466.v039638]
          exact mul_le_mul (hwt α) (hn α (Finset.mem_univ _) (E' α) (w745764 α)) dist_nonneg (by linarith)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w902749]
          push_cast
          ring

theorem w169914 {κ m M : ℕ} [NeZero M] (b : ℤ) (Z : w536022 κ m → ZMod M) (k : Fin κ) (i : Fin (m + 1)) :
    w786356 (b : ZMod M) (fun l => Z (k, l)) i = v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b Z (k, i) := by
  classical
  simp only [w786356, w846005, Matrix.mulVec, dotProduct, v516095]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (m + 1) => i < l)]
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => ¬ i < l),
      ((l : ℕ).choose i : ZMod M) * (b : ZMod M) ^ ((l : ℕ) - i) * Z (k, l) = Z (k, i) := by
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro l hl w713276
      have hli : (l : ℕ) < i := by
        have := (Finset.mem_filter.mp hl).2
        have : l < i := lt_of_le_of_ne (not_lt.mp this) w713276
        exact this
      simp [Nat.choose_eq_zero_of_lt hli]
  rw [h2, add_comm]
  congr 1
  push_cast
  simp

theorem w421512 {m : ℕ} (i : Fin (m + 1)) (a : ℕ → ℝ → ℝ≥0) :
    ((m : ℕ) - (i : ℕ)) • a = ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • a := by
  funext j μ
  simp [nsmul_eq_mul]

variable {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

theorem w174811 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    {E' : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ n)} (w745764 : w369767 fun o α => E' α o) :
    ∃ 𝒦 : Set (w.core P).W'.M.F, w062227 𝒦 ∧ (∀ α, w255659 (w.sys P h7) n a (E' α) ∈ 𝒦) ∧
      ∀ y ∈ 𝒦, w521195 y :=
  w525773 (w003893 w745764) fun α =>
    ⟨(Cone.w005909 (w.sys P h7) ha).w252960 _ (w684230 w745764 α),
      (Cone.w005909 (w.sys P h7) ha).eqv.v062926 (w684230 w745764 α)⟩

theorem w491546 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (b : ℤ)
    (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ n))
    (w745764 : w369767 fun o α => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α)
    {𝒦 : Set (w.core P).W'.M.F} (hK : w062227 𝒦)
    (hmem : ∀ α, w255659 (w.sys P h7) n a
      (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) ∈ 𝒦) :
    (w381257 Finset.univ fun k : Fin κ =>
      w497057 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b)) =
    w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w255659 (w.sys P h7) n a
      (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) := by
  have w220495 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      w255659 (w.sys P h7) n (((m : ℕ) - (i : ℕ)) • a) (fun o => w786356 (b : ZMod ((P : ℕ) ^ n))
        (fun l => E (k, l) o) i) =
      ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • w255659 (w.sys P h7) n a
        (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
    intro k i
    have w573381 : (fun o => w786356 (b : ZMod ((P : ℕ) ^ n)) (fun l => E (k, l) o) i) =
        fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i) := by
      funext o; exact w169914 b (fun β => E β o) k i
    rw [w573381, w421512 i a]
    exact Cone.w524991 (w.sys P h7) ha _ ((w834876.1 w745764).1 (k, i))
  calc (w381257 Finset.univ fun k : Fin κ =>
      w497057 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b))
      = w381257 Finset.univ fun k : Fin κ => w381257 Finset.univ fun i : Fin (m + 1) =>
          ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • w255659 (w.sys P h7) n a
            (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
        refine w660159 fun k _ => ?_
        simp only [w497057, w085783, Cone.v896483]
        exact w660159 fun i _ => w220495 k i
    _ = _ := by
        have w728137 := hK.w010747 (σ := Fin κ) (τ := Fin (m + 1))
          (w := fun q : Fin κ × Fin (m + 1) => ((m : ℝ≥0) - ((q.2 : ℕ) : ℝ≥0)) • w255659 (w.sys P h7) n a
            (fun o => v516095 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) q))
          (fun q => hK.smul _ _ (hmem q))
        exact w728137.symm

theorem w895552 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ n))
    (w904687 : ∀ α, w369767 (E α)) {𝒦 : Set (w.core P).W'.M.F} (hK : w062227 𝒦)
    (hmem : ∀ α : w536022 κ m, w255659 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) ∈ 𝒦) :
    (w381257 Finset.univ fun k : Fin κ =>
      w497057 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none) =
    w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
      w255659 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) := by
  classical
  set u : w536022 κ m → (w.core P).W'.M.F := fun α => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
    w255659 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) with w428303
  have hu : ∀ α, u α ∈ 𝒦 := fun α => hK.smul _ _ (hmem α)
  have w220495 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      w255659 (w.sys P h7) n (((m : ℕ) - ((Fin.rev i : Fin (m + 1)) : ℕ)) • a) (fun o => E (k, i) o) =
        u (k, Fin.rev i) := by
    intro k i
    simp only [w428303, Fin.rev_rev]
    rw [w421512 (Fin.rev i) a]
    exact Cone.w524991 (w.sys P h7) ha _ (w904687 (k, i))
  set e : Fin κ × Fin (m + 1) → w536022 κ m := fun q => (q.1, Fin.rev q.2) with w878028
  have he : ∀ x ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))), ∀ y ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))),
      e x = e y → x = y := by
    intro x _ y _ h
    simp only [w878028, Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  have w102701 : (Finset.univ : Finset (Fin κ × Fin (m + 1))).image e = Finset.univ :=
    Finset.image_univ_of_surjective fun q => ⟨(q.1, Fin.rev q.2), by simp [w878028]⟩
  calc (w381257 Finset.univ fun k : Fin κ =>
      w497057 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none)
      = w381257 Finset.univ fun k : Fin κ => w381257 Finset.univ fun i : Fin (m + 1) => u (k, Fin.rev i) := by
        refine w660159 fun k _ => ?_
        simp only [w497057, w541456, Cone.v896483, Function.comp]
        exact w660159 fun i _ => w220495 k i
    _ = w381257 Finset.univ fun q : Fin κ × Fin (m + 1) => u (e q) :=
        (hK.w010747 (σ := Fin κ) (τ := Fin (m + 1)) (w := fun q => u (e q)) fun q => hu _).symm
    _ = w381257 ((Finset.univ : Finset (Fin κ × Fin (m + 1))).image e) u :=
        w870219 hK u hu e Finset.univ he
    _ = w381257 Finset.univ u := by rw [w102701]

end w920300.w798474
