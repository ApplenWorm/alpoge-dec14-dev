import P.M45735
import P.M77165

namespace w439130.w966260.w980052
open w351061 w439130.E.w980052 w439130.E.v692232 w439130.V.v748001

theorem w773648 (S N : ℕ) : w038215 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S generalizing N with
  | zero => simp [w038215]
  | succ S ih =>
    rw [pow_succ' 2, pow_mul]
    exact (ih (w269027 N)).trans (Nat.pow_le_pow_left (by rw [w269027]; nlinarith) _)

theorem w949915 (G c n : ℕ) : w474531 G c n ≤ 2 * c * (G + 2) ^ n := by
  induction n with
  | zero => simp only [w474531, pow_zero]; omega
  | succ n ih =>
    rw [w474531, pow_succ]
    nlinarith [Nat.mul_le_mul_left (G + 1) ih, Nat.le_mul_of_pos_right (2 * c) (show 0 < (G + 2) ^ n by positivity)]

theorem w566982 (h y : ℕ) : w719260 (h + 1) y = w719260 h (2 ^ y) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [w719260, ih, w719260]

theorem w677410 (h y c : ℕ) : w719260 h (y + c) ≤ w719260 (h + c) y := by
  induction c generalizing h with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← add_assoc, ← add_assoc, add_right_comm h]
    exact ((w834081 h Nat.lt_two_pow_self).trans (w566982 h _).ge).trans (ih _)

def v654409 {α : Type} (s : α → ℕ) (j c : ℕ) (f : α → ℕ) : Prop :=
  ∀ h y x, 20 ≤ y → w098372 h y 0 (s x) → w098372 (h + j) y c (f x)

namespace v654409
variable {α : Type} {s f g : α → ℕ} {j j' c c' J C : ℕ}

theorem mono (h : v654409 s j c f) (hj : j ≤ j') (hc : c ≤ c') : v654409 s j' c' f := fun k y x hy hx => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact (h k y x hy hx).mono hc
  | succ i ih => exact (ih (Nat.le_add_right _ _)).up
theorem v558824 (h : v654409 s j c f) (hg : ∀ x, g x ≤ f x) : v654409 s j c g := fun k y x hy hx =>
  (h k y x hy hx).v558824 (hg x)
theorem self : v654409 s 0 0 s := fun _ _ _ _ hx => hx
theorem const (n : ℕ) : v654409 s 0 n fun _ => n := fun _ _ _ _ _ =>
  w397003 ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
theorem add (hf : v654409 s j c f) (hg : v654409 s j' c' g) : v654409 s (max j j') (max c c' + 2) fun x => f x + g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).add (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem mul (hf : v654409 s j c f) (hg : v654409 s j' c' g) : v654409 s (max j j') (max c c' + 2) fun x => f x * g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).mul (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem v368178 {e : ℕ} (hf : v654409 s j c f) : v654409 s j (c + e) fun x => f x ^ e :=
  fun k y x hy hx => (hf k y x hy hx).pow e
theorem pow (hf : v654409 s j c f) (hg : v654409 s j' c' g) :
    v654409 s (max (j - 1) j' + 1) (max c c' + 2) fun x => f x ^ g x := fun k y x hy hx =>
  w098372.v994885 (hf.mono (j' := max (j - 1) j' + 1) (by omega) le_rfl k y x hy hx)
    (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem v038148 (hf : v654409 s j c f) : v654409 s (j + 1) (c + 2) fun x => (f x).factorial :=
  ((hf.pow hf).v558824 fun _ => Nat.factorial_le_pow _).mono (by omega) (by omega)
theorem v121055 (hf : v654409 s j c f) : v654409 s j c fun x => f x - g x := hf.v558824 fun _ => Nat.sub_le _ _
theorem comp {β : Type} {t F : β → ℕ} {u : α → β} (hF : v654409 t J C F) (hu : v654409 s j c fun x => t (u x)) :
    v654409 s (j + J) (c + C) fun x => F (u x) := fun k y x hy hx => by
  rw [← add_assoc]
  exact (hF _ _ _ (le_add_right hy) (hu k y x hy hx).w340776).w505967
theorem v078602 {F : ℕ → ℕ} (hF : v654409 (fun b => b) j c F) :
    v654409 (fun b => b) j (max 3 c + 2) fun b => ∑ i ∈ Finset.range (b + 1), F i := fun k y b hy hb => by
  refine ((((self (s := fun b => b)).add (const 1)).mono j.zero_le le_rfl k y b hy hb).mul
    (b := 2 ^ 2 ^ w719260 (k + j) (y + c)) le_rfl).v558824 ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    hF k y i hy (hb.v558824 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).trans (by rw [Finset.card_range, smul_eq_mul])
theorem w228978 (hf : v654409 s j c f) (hc : c ≤ 10 ^ 6) : v654409 s (j + 1) 0 f := fun k y x hy hx => by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : 20 + z + c ≤ 2 ^ (20 + z) := by
    have : z < 2 ^ z := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  exact (hf k _ x hy hx).trans ((w834081 (k + j + 2) this).trans (w566982 (k + j + 2) _).ge)
theorem v987712 {F : ℕ → ℕ} (hF : v654409 (fun b => b) J C F) (hf : v654409 s j c f) :
    v654409 s (j + J) (c + C) fun x => F (f x) := hF.comp hf
theorem v222264 (hf : v654409 s j c f) : v654409 s (j - 1) c fun x => Nat.log 2 (f x) := fun k y x hy hx =>
  (Nat.log_mono_right (hf.mono (j' := j - 1 + 1) (by omega) le_rfl k y x hy hx)).trans_eq (Nat.log_pow one_lt_two _)
theorem elim (hf : v654409 s j c f) (hg : v654409 s j' c' g) :
    v654409 s (max j' (j + 2)) (max c c' + 10) fun x => w038215 (f x) (g x) :=
  (((hg.add (const 1)).pow ((const 2).pow hf)).v558824 fun _ => (Nat.le_succ _).trans (w773648 _ _)).mono (by omega) (by omega)
theorem v485831 {u : α → ℕ} (hf : v654409 s j c f) (hg : v654409 s j' c' g) (hu : v654409 s J C u) :
    v654409 s (max (max j j') (J + 1)) (max (max c c') C + 10) fun x => w474531 (f x) (g x) (u x) :=
  ((((const 2).mul hg).mul ((hf.add (const 2)).pow hu)).v558824 fun _ => w949915 _ _ _).mono (by omega) (by omega)
end v654409

section
open w930355 w930355.w003757 v534810

theorem w461560 : v654409 (fun b => b) 0 60 w218129 ∧ v654409 (fun b => b) 0 60 w402889.w255616 ∧
    v654409 (fun b => b) 0 60 v633830.w888053 ∧ v654409 (fun b => b) 0 60 w681729 ∧
    v654409 (fun b => b) 1 60 w781288.w118327 ∧ v654409 (fun b => b) 1 60 w251779.w212562 ∧
    v654409 (fun b => b) 0 60 w974133.w532063 ∧ v654409 (fun b => b) 1 60 w549963.w017038 ∧
    v654409 (fun b => b) 1 60 w314825 ∧ v654409 (fun b => b) 1 60 w353694 ∧ v654409 (fun b => b) 1 60 w491716 := by
  delta w218129 w402889.w255616 v633830.w888053 v633830.w074487 v633830.w249736
    v633830.w227166 v633830.w774553 w681729 w781288.w118327 w251779.w212562
    w251779.w701933 w251779.w019453 w251779.w566407
    w251779.w285519 w974133.w532063 w974133.w863038
    w974133.w950061 w549963.w017038 w549963.w494040 w549963.w802950 w549963.w589994
    w549963.w597708 w314825 w491716 w353694 w621050
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply v654409.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact v654409.self | exact v654409.const _ | apply v654409.add | apply v654409.mul
        | apply v654409.v368178 | apply v654409.pow | apply v654409.v038148 | apply v654409.v121055
    all_goals decide

open v654409 in
theorem w536237 : v654409 (fun b => b) 20 2000 w391297 := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := w461560
  have field : v654409 (fun b => b) 1 200 (w781288.w720181 w681729) :=
    ((hP.v078602.comp hI).add hI).mono (by decide) (by decide)
  have values : v654409 (fun b => b) 2 130 w054115 :=
    (hF.comp ((((const 2).mul self).add (const 1)).add hS)).mono (by decide) (by decide)
  have u₁ := (values.add ((const 2).mul self)).add (const 2)
  have w188269 := (hF.comp u₁).add u₁
  have family : v654409 (fun b => b) 4 300 (w261752.w386924 w549963.w017038 w054115) :=
    ((hF.comp w188269).add w188269).mono (by decide) (by decide)
  have v₀ := (const (s := fun b : ℕ => b) 2).mul ((self.mul self).add self)
  have v₁ := (self.add v₀).add (self.mul v₀)
  have v₂ := (hC.comp v₁).add v₁
  have v₃ := (self (s := fun b : ℕ => b)).add (const 1)
  have rep : v654409 (fun b => b) 0 200 (w406237 w974133.w532063) :=
    (v₃.mul (v₃.mul (v₂.add (self.mul (hC.comp v₂))))).mono (by decide) (by decide)
  have parts : v654409 (fun b => b) 4 310 (w638529 (w781288.w720181 w681729)
      w251779.w212562 w974133.w532063) :=
    ((((field.add hE).add rep).add values).add family).mono (by decide) (by decide)
  delta w391297
  generalize w638529 (w781288.w720181 w681729) w251779.w212562
    w974133.w532063 = G at parts ⊢
  have step : v654409 (fun b => b) 4 312 (w579509 G) := self.add parts
  exact ((step.comp ((step.comp (step.comp (step.comp step))).add hN)).add (parts.add self).v038148).mono
    (by decide) (by decide)

open v654409 in
theorem w456036 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hG : v654409 (fun b => b) 20 3000 G)
    (hT : v654409 (fun p : ℕ × ℕ => p.1 + p.2) 15 3000 fun p => T p.1 p.2) (s : ℕ) :
    v654409 (fun b => b) (96 * s + 21) 0 (w821661 G T s) := by
  induction s with
  | zero => exact hG.w228978 (by norm_num)
  | succ s ih =>
    have r : v654409 (fun b => b) _ _ fun b => w821661 G T s (G^[4] b) :=
      ih.comp (hG.comp (hG.comp (hG.comp hG)))
    have t := hT.comp (u := fun b => (G b, 2 * w821661 G T s (G^[4] b))) (hG.add ((const 2).mul r))
    exact (((t.add ((const 4).mul r)).add ((const 2).mul (hG.comp hG))).w228978 (by norm_num)).mono (by omega) le_rfl
end

open v534810 Loc Loc.w925180 Loc.v686540 Loc.w809669 w279396 w249689 w249689.w630761 w738162 w191466 in
theorem w700292 : v654409 (fun b => b) 2 50 (w443803 w038215) ∧
    (v654409 (fun p : ℕ × ℕ => p.1 + p.2) 3 120 fun p => w978928 w038215 p.1 p.2) ∧ v654409 (fun b => b) 0 55 w150123 ∧
    v654409 (fun b => b) 2 255 w883049 ∧ v654409 (fun b => b) 2 2150 (w258818 w590049) := by
  have step : ∀ (j c : ℕ) {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → v654409 (fun b => b) j c F' →
      (v654409 (fun b => b) j c F → P) → P := fun _ _ _ _ _ e h k => k (h.v558824 fun g => (e g).le)
  have f : v654409 (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.1 := v654409.self.v558824 fun _ => Nat.le_add_right _ _
  have g : v654409 (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.2 := v654409.self.v558824 fun _ => Nat.le_add_left _ _
  refine step 0 10 (w583693.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (w759303.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (w978841.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (w976135.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 75 (w828597.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (w290142.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 90 (w321709.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 100 (w801273.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 135 (w615815.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 160 (w642404.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 30 (w084453.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (w558588.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 60 (w885196.eq_1 w558588) ?_ fun _ => ?_
  rotate_left
  refine step 1 65 (w599081.eq_1 w558588) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (w351058.eq_1 w127720) ?_ fun _ => ?_
  rotate_left
  refine step 2 225 (w385048.eq_1 w127720 w642404) ?_ fun _ => ?_
  rotate_left
  refine step 2 235 (w705518.eq_1 w127720 (w885196 w558588) (w599081 w558588) w642404) ?_ fun _ => ?_
  rotate_left
  refine step 2 255 (w815969.eq_1 w127720 (w885196 w558588) (w599081 w558588) w642404) ?_ fun _ => ?_
  rotate_left
  refine step 0 10 (w884276.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 25 (w550668.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 50 (w443803.eq_1 w038215) ?_ fun _ => ?_
  rotate_left
  refine step 0 45 (w942959.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (w778976.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 55 (w150123.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 15 (w764206.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2020 (w155496.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (w269308.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2030 (w156995.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2050 (w881093.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 2065 (w087422.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2100 (w253860.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (w194281.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (w234182.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine step 2 2150 (w258818.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try delta w978928 w443330 v258190 w042063 w248361 v088870 w553117 w771857 w450973 w692957 w500834
    try delta w883049 w273865 w281057 w911306 w475049 w492142 w047437.bound w708630 w611554
    apply v654409.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact v654409.self | exact v654409.const _ | apply v654409.add | apply v654409.mul
        | apply v654409.v368178 | apply v654409.pow | apply v654409.v038148 | apply v654409.v222264 | apply v654409.elim
        | apply v654409.v485831 | (apply v654409.v987712; assumption) | delta w590049 w201277 w127720
    all_goals decide

open v654409 in
theorem w868685 {z : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {j c J C : ℕ} (hz : v654409 (fun b => b) j c z)
    (hT : v654409 (fun p : ℕ × ℕ => p.1 + p.2) J C fun p => T p.1 p.2) :
    v654409 (fun p : ℕ × ℕ => p.1 + p.2) (j + J) (c + C + 6) fun p => v534810.w509768 z T p.1 p.2 := by
  have f := hz.comp (self.v558824 fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2)
  have t := hT.comp (u := fun p : ℕ × ℕ => (z p.1, p.2)) (f.add (self.v558824 fun p => Nat.le_add_left p.2 p.1))
  exact ((t.add (const 1)).mul f).mono (by omega) (by omega)

open v654409 v534810 in
theorem w927675 (d n : ℕ) : w237634 d n ≤ w719260 (100 * (d + 1)) (d + n) := by
  obtain ⟨w512847, hH, hD, -, -, -, -, -, -, -, hF⟩ := w461560
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := w700292
  have hB : v654409 (fun b => b) 6 130 E.w858269 := fun _ _ _ hy hx => w448740 hy hx
  have hK : v654409 (fun b => b) 6 2510 (w713848 w590049 w883049) := by
    delta w713848 Function.comp
    exact h₀.v987712 (h₂.v987712 (h₃.v987712 h₄))
  have hG := (((((hD.add w512847).add hH).add w536237).add (hK.comp hF)).add
    ((const 100).mul (v368178 (e := 5) (self.add (const 1))))).v078602
  have hT := (const 2).mul (w868685 hF (w868685 h₄ (w868685 h₃ (w868685 h₂
    (T := fun g m => (E.w858269 (w978928 w038215 g m) + 1) * w978928 w038215 g m) (((hB.v987712 h₁).add (const 1)).mul h₁)))))
  have h := w456036 (T := fun b m => 2 * w509768 w491716 (w970499 E.w858269 w590049 w883049) b m)
    (hG.mono (by decide) (by decide)) (hT.mono (by decide) (by decide)) d 0 (d + n + 20) (d + 2 * n + 5) (by omega)
    (w397003 (a := d + 2 * n + 5) (by
      have : d + n < 2 ^ (d + n) := Nat.lt_two_pow_self
      rw [add_zero, pow_add]
      omega))
  have e : 100 * (d + 1) = 0 + (96 * d + 21) + 2 + (4 * d + 77) := by ring
  rw [e]
  exact (le_trans h (w834081 (0 + (96 * d + 21) + 2) (by omega))).trans (w677410 _ _ _)

end w439130.w966260.w980052

theorem w439130.w966260.w571763 : w351061.w210039 := fun d n F _ _ hF x h0 h1 =>
  (w559509 d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (w980052.w927675 d n)))
