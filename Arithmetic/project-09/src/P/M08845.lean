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
  v468098 (Sum.elim (fun q : Bool × (w433119 x w ⊕ w681938 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
          fun q : Bool × w433119 x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def w464261 (x w : ℕ) (α : J × w426015 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def w143642 (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ w613442) → F), w071100 (fun j k => c (j, k)) →
  ∀ α : J × w426015 (x + 1) → F, v468098 (fun r : J × w433119 κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + w464261 x w α)
    fun z => ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (w859874 κ (Sum.elim (Sum.elim c z) y) * w682678 y)
def Core (m : J → w704268 x → F) (α : w227138 x → J × w426015 (x + 1) → F) (z : w040886 J w613442 x w → F) : w654877 :=
  ∑ σ : J × w681938 x w → F, (∑ θ : J → w492462 x × Fin w → F, v777704 (∀ j, θ j = θ (w762674 c j)) *
    w389865 A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, v777704 (∀ j, Y (j, .inl (.inl true)) = α κ j) * (v159054 w859874 c m (fun j q => σ (j, q)) κ Y * w682678 Y)

lemma w581552 {Λ : Type} (sd : Λ → Bool) (r : Bool × w433119 x w → Λ) : v468098 sd (x * w) fun z => w702952 fun q => z (r q) :=
  ((v468098.v227210 fun k => (v468098.w386586 (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (w781523 _).symm

def v632250 (h : Bool) : w040886 J w613442 x w ⊕ J × w681938 x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
def v467792 (h : Bool) (m : w704268 x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def w397511 (m : J → w704268 x → F) (z : w040886 J w613442 x w ⊕ J × w681938 x w → F) (j : J) (θ : w492462 x × Fin w → F) : w654877 :=
  v054334 A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A w859874 c} {π : J → J} {m : J → w704268 x → F}
lemma w844381 (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    v468098 (v632250 c h) (v467792 h (m j) w) fun y => ∑ θ, w397511 A c m y j θ := by
  refine (((v468098.v227210 fun q => v468098.v807956 (T := fun y => v777704 (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (w581552 (v632250 c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [v467792, z])).congr fun y => ?_
  have e : ∀ θ : w492462 x × Fin w → F, Sum.elim (0 : w704268 x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [w397511, v054334, a, z, ite_false, e, ← w123454, mul_assoc, w967944, w781523,
    funext_iff (g := (0 : w681938 x w → F)), Pi.zero_apply]

lemma w261455 (h0 : w773527 A) (h2 : w562549 A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    v468098 (v632250 c h) (v467792 h (m j) w + v467792 h (m j') w) fun y => ∑ θ, w397511 A c m y j θ * w397511 A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).w876644 (w020741 := v632250 c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [v632250, k])).mul
    (w581552 (v632250 c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [v467792, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [w397511, v054334, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl

lemma w579383 (h3 : w143642 w859874 γ) (h : Bool) (κ : w227138 x) (v : w071100 fun j k => w292559 c (fun j => m j (.inr κ)) (j, k))
    (α : J × w426015 (x + 1) → F) : v468098 (v632250 c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + w464261 x w α else 0)
      fun y => ∑ Y, v777704 (∀ j, Y (j, .inl (.inl true)) = α j) * (v159054 w859874 c m (fun j q => y (.inr (j, q))) κ Y * w682678 Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).w876644 (w020741 := v632250 c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [v632250, e, w292559]
  · refine v468098.v807956 false fun y y' o => ?_
    have : ∀ q : J × w433119 κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [v632250, e])
    simp only [v159054, this]

lemma w634235 (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, v467792 h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have w583709 : ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← w950762 fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_ : j ∈ univ) => z j
  have w462446 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w) =
      ∑ j, ∑ κ : Fin (x + 2), if m j (.inr (h, κ)) = 1 then (κ.1 * w : ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at w583709
  simp only [v467792, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, w462446, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right w583709 w.cast_nonneg]

lemma w578956 (h0 : w773527 A) (h2 : w562549 A) (h3 : w143642 w859874 γ) (v : w071100 c) (z : ∀ j, w268656 (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (w762674 c j)) (α : w227138 x → J × w426015 (x + 1) → F) (h : Bool) :
    v468098 (Sum.elim (fun _ => false) fun q : Bool × J × w433119 x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, w464261 x w (α (h, κ))) (Core A w859874 c m α) := by
  have hi := w315304 c v
  have one : ∀ j : {j // v208099 c j}, v468098 (v632250 c h)
      (v467792 h (m j) w + if w762674 c j = j then 0 else v467792 h (m (w762674 c j)) w)
      fun y => ∑ θ, w397511 A c m y j θ * if w762674 c j = j then 1 else w397511 A c m y (w762674 c j) θ := fun ⟨j, a⟩ => by
    by_cases n : w762674 c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using w844381 h (w425283 hi n) ((z j).1 (w425283 hi n))
    · simpa only [n, ite_false] using w261455 h0 h2 h (w506883 hi n a) (e j)
  refine ((v468098.v078602 _ ((v468098.v227210 one).mul (v468098.v227210 fun κ =>
    w579383 h3 h κ (w200995 (L := Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := w634235 (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (w916718 hi) fun j => v467792 h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← v236714 (w916718 hi) fun j θ => w397511 A c m (Sum.elim y σ) j θ]
    rfl

end
end w357961.v810778.w787142
