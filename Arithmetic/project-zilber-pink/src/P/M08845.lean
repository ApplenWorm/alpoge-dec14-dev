module

public import P.M59966

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J w613442 T : Type} [Fintype J] [Fintype w613442] [Fintype T]
  (A : w617791 x w) (w859874 : w547491 J w613442 T x w) (c : J → Bool ⊕ w613442 → F)

abbrev w040886 (J w613442 : Type) (x w : ℕ) := J × ((Bool ⊕ w613442) ⊕ w433119 x w) ⊕ Bool × J × w433119 x w
def w562549 : Prop := ∀ h a m,
  v468098 (Sum.elim (fun q : Bool × (w433119 x w ⊕ w681938 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1
          == h)
          fun q : Bool × w433119 x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def w464261 (x w : ℕ) (α : J × w426015 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def w143642 (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ w613442) → F), w071100 (fun j k => c (j, k))
    →
  ∀ α : J × w426015 (x + 1) → F, v468098 (fun r : J × w433119 κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + w464261 x w α)
    fun z => ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (w859874 κ (Sum.elim (Sum.elim c z) y) * w682678
        y)
def Core (m : J → w704268 x → F) (α : w227138 x → J × w426015 (x + 1) → F) (z : w040886 J w613442 x w → F) : w654877 :=
  ∑ σ : J × w681938 x w → F, (∑ θ : J → w492462 x × Fin w → F, v777704 (∀ j, θ j = θ (w762674 c j)) *
    w389865 A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j =>
            Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, v777704 (∀ j, Y (j, .inl (.inl true)) = α κ j) * (v159054 w859874 c m (fun j q => σ (j, q)) κ Y *
        w682678 Y)

lemma w581552 {Λ : Type} (sd : Λ → Bool) (r : Bool × w433119 x w → Λ) : v468098 sd (x * w) fun z => w702952 fun q
    => z (r q) := by
  refine ((v468098.v227210 fun k : w433119 x w => v468098.w386586 (sd := sd) (r (false, k)) (r (true, k))).mono
      ?_).congr
    fun z => ?_
  · calc _ ≤ ∑ _k : w433119 x w, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = x * w := by simp
  · simp only [w702952, w781523]

def v632250 (h : Bool) : w040886 J w613442 x w ⊕ J × w681938 x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1)
      && q.2.1 == h
def v467792 (h : Bool) (m : w704268 x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def w397511 (m : J → w704268 x → F) (z : w040886 J w613442 x w ⊕ J × w681938 x w → F) (j : J) (θ : w492462 x × Fin w → F) : w654877
    :=
  v054334 A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A w859874 c} {π : J → J} {m : J → w704268 x → F}
lemma w844381 (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    v468098 (v632250 c h) (v467792 h (m j) w) fun y => ∑ θ, w397511 A c m y j θ := by
  refine (((v468098.v227210 fun q : w681938 x w => v468098.v807956 (sd := v632250 c h) (T := fun y => v777704 (y (.inr (j,
      q)) = 0))
      (v632250 c h (.inr (j, q))) fun y y' hy => by rw [hy _ rfl]).mul
    (w581552 (v632250 c h) fun q => .inl (.inr (q.1, j, q.2)))).mono ?_).congr fun y => ?_
  · simp [v467792, z]
  · rw [Fintype.sum_eq_single 0]
    · simp [w397511, v054334, a, z, w781523, funext_iff]
    · intro θ n
      simp only [w397511, v054334, if_neg a, z]
      rw [w689352 fun p => n (funext fun k => by simpa using congrFun p.1 (.inr k)), zero_mul]

lemma w261455 (h0 : w773527 A) (h2 : w562549 A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j
    (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    v468098 (v632250 c h) (v467792 h (m j) w + v467792 h (m j') w) fun y => ∑ θ, w397511 A c m y j θ * w397511 A
            c m y j' θ := by
  obtain ⟨w456038, w475049, w303567, w824431⟩ := k
  refine (((h2 h (fun r => m j (.inl r)) fun κ => m j (.inr κ)).w876644 (w020741 := v632250 c h)
    (Sum.elim (fun q => q.2.elim (fun l => .inl (.inl (cond q.1 j' j, .inr l)))
      fun s => .inr (cond q.1 j' j, s)) fun q => .inl (.inr (q.1, j, q.2))) ?_).mul
    (w581552 (v632250 c h) fun q => .inl (.inr (q.1, j', q.2)))).mono ?_ |>.congr fun y => ?_
  · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [v632250, w475049, w824431]
  · rw [← e]; simp only [v467792]; linarith
  · simp only [w397511, v054334, if_pos w456038, if_pos w475049, if_pos w303567, if_neg w824431, ← e, sum_mul,
      Fintype.prod_bool]
    refine sum_congr rfl fun θ _ => ?_
    rw [h0 _ _ (fun q => y (.inl (.inr (q.1, j', q.2)))) fun q => y (.inl (.inr (q.1, j, q.2))),
      ← mul_assoc, mul_comm (A false _)]
    congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl

lemma w579383 (h3 : w143642 w859874 γ) (h : Bool) (κ : w227138 x) (v : w071100 fun j k => w292559 c (fun j => m j (.inr
    κ)) (j, k))
    (α : J × w426015 (x + 1) → F) : v468098 (v632250 c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + w464261 x w α else 0)
      fun y => ∑ Y, v777704 (∀ j, Y (j, .inl (.inl true)) = α j) * (v159054 w859874 c m (fun j q => y (.inr (j,
          q))) κ Y * w682678 Y) := by
  by_cases hκ : κ.1 = h
  · rw [if_pos hκ]
    exact (h3 κ.2 (w292559 c fun j => m j (.inr κ)) v α).w876644 (w020741 := v632250 c h)
      (fun p => .inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p => by simp [v632250, w292559, hκ]
  · rw [if_neg hκ]
    exact v468098.v807956 false fun y y' hy => by
      simp only [v159054, fun p : J × w433119 κ.2 w => hy (.inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [v632250, hκ])]

lemma w634235 (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, v467792 h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2
        + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have h1 : (∑ κ : Fin (x + 2), wt (fun j => m j (.inr (h, κ))) : ℝ) ≤ card J := by
    exact_mod_cast (w950762 fun j κ => m j (.inr (h, κ))).symm.trans_le
      ((sum_le_sum fun j _ => z j).trans (by simp))
  have h2 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) =
      (∑ j, ∑ c : Fin (x + 2), if m j (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 +
        2 * w * ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) := by
    rw [sum_comm]
    simp only [w268307, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum,
      sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [v467792, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

lemma w578956 (h0 : w773527 A) (h2 : w562549 A) (h3 : w143642 w859874 γ) (v : w071100 c) (z : ∀ j, w268656 (c j (.inl
    true)) (m j))
    (e : ∀ j, m j = m (w762674 c j)) (α : w227138 x → J × w426015 (x + 1) → F) (h : Bool) :
    v468098 (Sum.elim (fun _ => false) fun q : Bool × J × w433119 x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, w464261 x w (α (h, κ))) (Core A w859874 c m
          α) := by
  have w573381 := w315304 c v
  have hP : ∀ j : {j // v208099 c j}, v468098 (v632250 c h)
      (v467792 h (m j) w + if w762674 c j.1 = j.1 then 0 else v467792 h (m (w762674 c j)) w)
      fun y => ∑ θ, w397511 A c m y j θ * if w762674 c j.1 = j.1 then 1 else w397511 A c m y (w762674 c j) θ
          :=
    fun j => if n : w762674 c j.1 = j.1 then by
      simpa only [if_pos n, mul_one, add_zero] using w844381 h (w425283 w573381 n) ((z j).1 (w425283
          w573381 n))
    else by simpa only [if_neg n] using w261455 h0 h2 h (w506883 w573381 n j.2) (e j)
  have ha := w634235 (m := m) (w := w) h fun j => (z j).2.1 h
  refine (v468098.v078602 (sd := Sum.elim (fun _ => false) fun q : Bool × J × w433119 x w => q.1 == h)
    (fun q : J × w681938 x w => decide (c q.1 (.inl false) = 1) && q.2.1 == h) (((v468098.v227210 hP).mul
      (v468098.v227210 fun κ => w579383 h3 h κ ((w435435 (L := Unit) (b := fun j => m j (.inr κ)) w573381 fun j =>
        ⟨fun a => by rw [(z j).1 a]; rfl, congrFun (e j) (.inr κ)⟩).1) (α κ))).mono ?_)).congr
    fun y => sum_congr rfl fun σ _ =>
      congrArg₂ (· * ·) (v236714 (w916718 w573381) fun j => w397511 A c m (Sum.elim y σ) j) rfl
  rw [← sum_pair (w916718 w573381) fun j => v467792 h (m j) w]
  cases h <;> simp [Fintype.sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end
end w357961.v810778.w787142
