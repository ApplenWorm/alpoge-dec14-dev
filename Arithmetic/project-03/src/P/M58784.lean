module
public import P.M90199
public import P.M35996

@[expose] public section

namespace w439130.w364882
open w439130.V.w618655

def w284309 : ℕ → ℕ := fun b => (b + 2) ^ (b + 2)

theorem w737924 : w767388 w284309 :=
  ⟨fun a b h => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem w731055 : Computable w284309 := by
  have w462571 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have w081924 : Primrec fun b : ℕ => b + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (w462571.comp w081924 w081924).to_comp

theorem w106588 (h : w011933) : Computable w832872 := by
  have hi : ∀ i, Computable (w126701^[i] w284309) := fun i => by
    induction i with
    | zero => exact w731055
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hi 6

theorem w721854 : w832872 = w126701 (w126701 (w126701^[4] w284309)) := by
  change w126701^[4 + 1 + 1] w284309 = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem w120644 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem w717458 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem w258389 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    w126701 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact w120644 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := w717458 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := w717458 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem w069405 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : w126701^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact w258389 (by omega) ih b

theorem w598246 (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ack_three]
  norm_num at h
  omega

theorem w236790 (b : ℕ) : w284309 b ≤ (ack 4)^[5] b := by
  have hx : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
  have h₁ : w284309 b ≤ 2 ^ 2 ^ (2 * b + 4) :=
    calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left hx.le _
      _ = 2 ^ ((b + 2) * (b + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (2 * b + 4) := Nat.pow_le_pow_right (by norm_num) <|
        calc (b + 2) * (b + 2) ≤ 2 ^ (b + 2) * 2 ^ (b + 2) := Nat.mul_le_mul hx.le hx.le
          _ = 2 ^ (2 * b + 4) := by rw [← pow_add]; ring_nf
  have h₂ : 2 ^ 2 ^ (2 * b + 4) = ack 3 (ack 3 (2 * b + 1)) + 3 := by
    rw [w598246, w598246]
  have h₃ : ack 3 (ack 3 (2 * b + 1)) ≤ ack 4 (2 * b + 3) := by
    have h := w120644 3 2 (2 * b + 1)
    rw [show 2 + (2 * b + 1) = 2 * b + 3 by ring] at h
    exact h
  have h₄ : ack 4 (2 * b + 3) + 3 ≤ ack 4 (2 * b + 4) := by
    have h : ack 4 (2 * b + 4) = ack 3 (ack 4 (2 * b + 3)) := ack_succ_succ 3 (2 * b + 3)
    have h' := add_add_one_le_ack 3 (ack 4 (2 * b + 3))
    omega
  have h₅ : 2 * b + 4 ≤ ack 4 b := by
    have h := w598246 b
    have h' : ack 3 b ≤ ack 4 b := ack_mono_left b (by norm_num)
    have hb : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (b + 3) = 2 ^ b * 8 := by rw [pow_add]; norm_num
    omega
  have h₆ : ack 4 (ack 4 b) ≤ (ack 4)^[5] b :=
    calc ack 4 (ack 4 b) = (ack 4)^[2] b := rfl
      _ ≤ (ack 4)^[2] ((ack 4)^[3] b) :=
        (ack_mono_right 4).iterate 2 (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 4 x).le) 3 b)
      _ = (ack 4)^[5] b := by rw [← Function.iterate_add_apply]
  have h₇ := ack_mono_right 4 h₅
  omega

theorem w342603 (g : ℕ) : w832872 g ≤ ack 11 (g + 5) := by
  rw [Nat.add_comm]
  exact (w069405 w236790 6 g).trans (w120644 10 5 g)

theorem w818269 (w604009 : w337754) (w367947 : w887182) (w455396 : w428604)
    (w284270 : w355545) (w029676 : w708602) (w308054 : w581909)
    (w963021 : w350664) (w815812 : w985183) (w726068 : w346521)
    (w751233 : w885431) (w424560 : w647658) (w809145 : w457334) (w575914 : w987363)
    (w678756 : w301770) (w750970 : w162978) (w998847 : w801586)
    (w210538 : w029952) (w510503 : w340446) (w654569 : w891841)
    (w945493 : w988212) (w585167 : w297157) (w322199 : w011293)
    (w917086 : w325337) (w097480 : w805319) (w677950 : w804803)
    (w959963 : w582619) (w006186 : w465284) (w243047 : w094432)
    (w135305 : w440289) (w362385 : w986488) (w567622 : w867586)
    (w731408 : w203636) (size : ∀ G G', v383889 3 G G' → v074912.v602443 G')
    (w138827 : v074912.w862428) (w109543 : w011933) : v483322 := by
  have w614344 : w401576 := w029676 (w284270 w604009 w367947 w455396)
  have h₀ : w767388 w284309 := w737924
  have key : ∀ S, w767388 S → w855058 S w991617 → w855058 S v656840 → w855058 S w718599 →
      w855058 (w126701 (w126701 S)) fun G => w991617 G ∧ v849713 G ∧ w062003 G := by
    intro S hS sizes degrees w260558
    have step : ∀ {Q : (ℕ → ℕ) → Prop} (i : ℕ), (∀ G', Lift (S^[99 ^ i]) G' → Q G') →
        w855058 (S^[99 ^ (i + 1)]) Q := fun i h G' hG' => h G' (hS.w059522 i hG')
    have w156992 : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), w855058 (S^[99 ^ j]) A → j ≤ i → A (S^[99 ^ i]) :=
      fun i h hji => h _ fun b => hS.w991492 hji b
    have up : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), w855058 (S^[99 ^ j]) A → j ≤ i → w855058 (S^[99 ^ i]) A :=
      fun i h hji G hG => h G fun b => (hS.w991492 hji b).trans (hG b)
    have w461407 : w855058 (S^[99 ^ 0]) w991617 := fun G hG => sizes G fun b => by simpa using hG b
    have w648387 : w855058 (S^[99 ^ 0]) v656840 := fun G hG => degrees G fun b => by simpa using hG b
    have w796876 : w855058 (S^[99 ^ 0]) w718599 := fun G hG =>
      w260558 G fun b => by simpa using hG b
    have w343710 : w855058 (S^[99 ^ 1]) fun G => w589751 G fun Λ _ => IsField Λ :=
      step 0 fun G' h => w963021 w614344 _ G' h (w156992 0 w648387 le_rfl)
    have solve : w855058 (S^[99 ^ 1]) v129817 :=
      step 0 fun G' h => w751233 w614344 _ G' h (w156992 0 w648387 le_rfl)
    have saturation : w855058 (S^[99 ^ 1]) v334149 :=
      step 0 fun G' h => w809145 w614344 _ G' h (w156992 0 w648387 le_rfl)
    have w284822 : w855058 (S^[99 ^ 1]) w124879 :=
      step 0 fun G' h => w750970 w614344 _ G' h (w156992 0 w648387 le_rfl)
    have w561380 : w855058 (S^[99 ^ 1]) w624621 := step 0 fun G' h =>
      w567622 _ G' h (w156992 0 w461407 le_rfl).1.2.1 (w156992 0 w461407 le_rfl).1.2.2.2.1
    have w501623 : w855058 (S^[99 ^ 1]) w013609 := step 0 fun G' h => w731408 _ G' h
    have w148654 : w855058 (S^[99 ^ 2]) w016441 := step 1 fun G' h =>
      w210538 _ G' h (w156992 1 w461407 (by norm_num)) (w156992 1 w796876 (by norm_num))
        (w156992 1 w561380 le_rfl) (w156992 1 w501623 le_rfl)
    have w817967 : w855058 (S^[99 ^ 1]) w806029 :=
      step 0 fun G' h => w654569 _ G' h (w156992 0 w461407 le_rfl)
    have w714047 : w855058 (S^[99 ^ 2]) v611657 :=
      step 1 fun G' h => w815812 _ G' h (w156992 1 w343710 le_rfl)
    have w721993 : w855058 (S^[99 ^ 2]) w319901 := step 1 fun G' h => w424560 _ G' h (w156992 1 solve le_rfl)
    have syzygies : w855058 (S^[99 ^ 3]) w143704 :=
      step 2 fun G' h => w726068 _ G' h (w156992 2 w343710 (by norm_num)) (w156992 2 w714047 le_rfl)
    have w788846 : w855058 (S^[99 ^ 3]) w715254 :=
      step 2 fun G' h => w917086 _ G' h (w156992 2 w721993 le_rfl)
    have w809610 : w855058 (S^[99 ^ 4]) w090038 :=
      step 3 fun G' h => w575914 _ G' h (w156992 3 syzygies le_rfl)
    have regular : w855058 (S^[99 ^ 5]) v703907 :=
      step 4 fun G' h => w678756 _ G' h (w156992 4 w809610 le_rfl) (w156992 4 solve (by norm_num))
    have w961102 : w855058 (S^[99 ^ 5]) w874488 := step 4 fun G' h => w998847 _ G' h (w156992 4 w809610 le_rfl)
    have linear : w855058 (S^[99 ^ 5]) v849713 := fun G hG =>
      ⟨up 5 syzygies (by norm_num) G hG, up 5 w714047 (by norm_num) G hG, up 5 solve (by norm_num) G hG,
        up 5 w721993 (by norm_num) G hG, up 5 saturation (by norm_num) G hG, up 5 w809610 (by norm_num) G hG,
        regular G hG, up 5 w284822 (by norm_num) G hG, w961102 G hG⟩
    have relations : w855058 (S^[99 ^ 6]) v281166 :=
      step 5 fun G' h => w510503 _ G' h (w156992 5 linear le_rfl) (w156992 5 w148654 (by norm_num))
    have w688782 : w855058 (S^[99 ^ 7]) v287062 := step 6 fun G' h =>
      w945493 _ G' h (w156992 6 linear (by norm_num)) (w156992 6 relations le_rfl) (w156992 6 w817967 (by norm_num))
    have kernel : w855058 (S^[99 ^ 7]) v983226 := step 6 fun G' h =>
      w585167 _ G' h (w156992 6 linear (by norm_num)) (w156992 6 relations le_rfl) (w156992 6 w817967 (by norm_num))
    have w744891 : w855058 (S^[99 ^ 7]) w597466 := step 6 fun G' h =>
      w322199 _ G' h (w156992 6 linear (by norm_num)) (w156992 6 relations le_rfl)
    have w715386 : w855058 (S^[99 ^ 8]) w352590 := step 7 fun G' h =>
      w097480 _ G' h (w156992 7 w461407 (by norm_num)) (w156992 7 linear (by norm_num))
        (w156992 7 w148654 (by norm_num)) (w156992 7 relations (by norm_num)) (w156992 7 w688782 le_rfl)
        (w156992 7 w788846 (by norm_num))
    have w312669 : w855058 (S^[99 ^ 8]) w077614 := step 7 fun G' h =>
      w243047 w677950 _ G' h (w156992 7 w461407 (by norm_num)) (w156992 7 kernel le_rfl)
    have below : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, w855058 (S^[99 ^ j]) A → j ≤ 99 → A (w126701 S) :=
      fun h hj => h _ fun b => hS.w111181 hj b
    have closure : w855058 (w126701 (w126701 S)) v251379 := fun G hG =>
      w135305 w959963 w006186 (w126701 S) G ⟨hS.w126701, hG⟩ (below w461407 (by norm_num))
        (below w148654 (by norm_num)) (below w312669 (by norm_num))
    have top : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, w855058 (S^[99 ^ j]) A → j ≤ 99 → w855058 (w126701 (w126701 S)) A :=
      fun h hj G hG => h G fun b => ((hS.w111181 hj b).trans (hS.w126701.w464388 b)).trans (hG b)
    exact fun G hG => ⟨top w461407 (by norm_num) G hG, top linear (by norm_num) G hG,
      ⟨top relations (by norm_num) G hG, top w688782 (by norm_num) G hG, top kernel (by norm_num) G hG,
        top w744891 (by norm_num) G hG, top w715386 (by norm_num) G hG, closure G hG⟩⟩
  have w605399 := size w284309 (w126701^[3] w284309) ⟨h₀, fun _ => le_rfl⟩
  have sizes : w855058 (w126701^[4] w284309) w991617 := fun G hG => by
    refine ⟨size w284309 G ⟨h₀, fun b => (h₀.w375972 3 1 b).trans (hG b)⟩,
      w138827 (w126701^[3] w284309) G ⟨h₀.w812168 3, fun b => ?_⟩ w605399.1 w605399.2.2.2.1⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' w126701 3 w284309]
    exact hG b
  have degrees : w855058 (w126701^[4] w284309) v656840 := fun G hG =>
    w308054 (w126701^[3] w284309) G ⟨h₀.w812168 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' w126701 3 w284309]
      exact hG b⟩
  have w260558 : w855058 (w126701^[4] w284309) w718599 := fun G hG =>
    w362385 (w126701^[3] w284309) G ⟨h₀.w812168 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' w126701 3 w284309]
      exact hG b⟩ w605399.1 w605399.2.2.2.1
  refine ⟨w614344, ?_, w106588 w109543, w342603, ?_⟩ <;> rw [w721854]
  · exact (h₀.w812168 4).w126701.w126701
  · exact key _ (h₀.w812168 4) sizes degrees w260558

end w439130.w364882
