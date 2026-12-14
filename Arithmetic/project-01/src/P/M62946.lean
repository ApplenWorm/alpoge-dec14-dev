import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M53868

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : w811617 n → k} {a a' b b' : w811617 n}
open w123946.w136695

theorem w507363 {G : Type} [AddCommGroup G] {z z' : G → k} {w : k}
    (H : ∀ a b c d γ, a + b + c + d = 2 • γ → z a * z b * z c * z d = w * (z' a * z' b * z' c * z' d))
    (s : ∀ β, ∃ γ, z (β + 2 • γ) ≠ 0) : ∃ (c : k) (χ : G → k), c ≠ 0 ∧ χ 0 = 1 ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x, χ x ^ 2 = 1) ∧ ∀ β, z β = c * χ β * z' β := by
  choose γ s using s
  have e := fun β => H _ _ _ _ (2 • (β + 2 • γ β)) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) +
    (β + 2 • γ β) = _ by module)
  have s' : ∀ β, z' (β + 2 • γ β) ≠ 0 := fun β o => by simpa [o, s β] using e β
  obtain ⟨ρ, r⟩ : ∃ ρ : G → k, ∀ β, z (β + 2 • γ β) = ρ β * z' (β + 2 • γ β) :=
    ⟨_, fun β => (div_mul_cancel₀ _ (s' β)).symm⟩
  have r₀ : ∀ β, ρ β ≠ 0 := fun β => left_ne_zero_of_mul (r β ▸ s β)
  have q : ∀ a b c d δ, a + b + c + d = 2 • δ → ρ a * ρ b * ρ c * ρ d = w := fun a b c d δ u => by
    have := H _ _ _ _ (δ + γ a + γ b + γ c + γ d) (show a + 2 • γ a + (b + 2 • γ b) + (c + 2 • γ c) +
      (d + 2 • γ d) = _ by linear_combination (norm := module) u)
    simp only [r] at this
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (s' a) (s' b)) (s' c)) (s' d)) ?_
    linear_combination this
  have o := r₀ 0
  refine ⟨ρ 0, fun x => ρ x / ρ 0, o, div_self o, fun x y => ?_, fun x => ?_, fun β => ?_⟩
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero (r₀ (x + y)) o) ?_
    linear_combination q (x + y) (x + y) 0 0 (x + y) (by module) - q x y (x + y) 0 (x + y) (by module)
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero o o) ?_
    linear_combination q x x 0 0 x (by module) - q 0 0 0 0 0 (by module)
  · have := H _ _ _ _ (2 • β + 3 • γ β) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) + β = _ by
      module)
    rw [r, ← q β β β β (2 • β) (by module)] at this
    rw [mul_div_cancel₀ _ o]
    refine mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero (r₀ β) (s' β))) ?_
    linear_combination this

theorem w948878 (x y : (n → ℤ) × (n → ℤ)) : w662402 (x + y) = w662402 x + w662402 y := by ext i <;> simp [w662402]

theorem w843930 (x : (n → ℤ) × (n → ℤ)) : w662402 x ∈ w829584 n := w230604.2 ⟨x, rfl⟩

theorem w373447 (l : (n → ℤ) × (n → ℤ)) (i : n) : w419095 (w662402 (Pi.single i 1, 0)) (w662402 l) = l.2 i ∧
    w419095 (w662402 (0, Pi.single i 1)) (w662402 l) = (-l.1 i : ℤ) := by
  simp [w419095, w662402, dotProduct, Pi.single_apply]

theorem w628660 (h : w702885 2 E θ) {χ : (n → ℤ) × (n → ℤ) → k} (h₀ : χ 0 = 1)
    (h₁ : ∀ x y, χ (x + y) = χ x * χ y) (h₂ : ∀ x, χ x ^ 2 = 1) :
    ∃ l, ∀ x, χ x = E (w419095 (w662402 x) (w662402 l)) := by
  classical
  let l : (n → ℤ) × (n → ℤ) := (fun i => if χ (0, Pi.single i 1) = 1 then 0 else -1,
    fun i => if χ (Pi.single i 1, 0) = 1 then 0 else 1)
  have ad : ∀ x y, E (w419095 (w662402 (x + y)) (w662402 l)) = E (w419095 (w662402 x) (w662402 l)) * E (w419095 (w662402 y) (w662402 l)) :=
    fun x y => by rw [← h.add, w948878, w584172, w584172, w584172, map_add, LinearMap.add_apply]
  have z : E (w419095 (w662402 0) (w662402 l)) = 1 := by simp [w419095, w662402, dotProduct, w265309 h]
  let P : AddSubgroup ((n → ℤ) × (n → ℤ)) :=
    { carrier := {x | χ x = E (w419095 (w662402 x) (w662402 l))}
      zero_mem' := h₀.trans z.symm
      add_mem' := fun {x y} a b => (h₁ x y).trans (by rw [ad, ← a, ← b])
      neg_mem' := fun {x} a => mul_left_cancel₀ (w506093 h (w419095 (w662402 x) (w662402 l))) (by
        rw [← ad, ← a, ← h₁, add_neg_cancel, h₀, z]) }
  have u : ∀ x, χ x = E (if χ x = 1 then 0 else 1) := fun x => by
    split_ifs with c
    · rw [c, w265309 h]
    · rw [h.one, (sq_eq_one_iff.1 (h₂ x)).resolve_left c]
  refine ⟨l, fun x => show x ∈ P from ?_⟩
  rw [show x = ∑ i, x.1 i • (Pi.single i 1, 0) + ∑ i, x.2 i • (0, Pi.single i 1) by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine add_mem (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
    (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
  · rw [(w373447 l i).1]
    simp [l]
  · rw [(w373447 l i).2]
    split_ifs with c <;> simp [l, c]

theorem w723628 (h : w702885 2 E θ) (A β : w811617 n) {l} (hl : l ∈ w829584 n) :
    T E θ A (β + l) = E (l.1 ⬝ᵥ l.2 + w419095 β l) * T E θ A β ∧
      T E θ (A + l) β = E (l.1 ⬝ᵥ l.2 + w419095 A l) * E (2 * w419095 β l) * T E θ A β := by
  rw [T, T, T, ← add_assoc, add_right_comm A l, h.w443008 _ l hl]
  simp only [← mul_assoc, ← h.add, w584172, map_add, LinearMap.add_apply, w403633 l A]
  constructor <;> congr 2 <;> ring

theorem w784665 (h : w392597 E θ) (h' : w392597 E θ') : w682678 E θ θ' a a' ↔ ∃ c, c ≠ 0 ∧
    ∀ β, 4 • β ∈ w829584 n → T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  refine exists_congr fun c => and_congr_right' ?_
  refine ⟨fun e β m => ?_, fun e => funext fun b => e _ (w454351 four_ne_zero b)⟩
  obtain ⟨z, hz⟩ := w230604.1 m
  obtain ⟨b, l, -⟩ := w924620 four_ne_zero hz
  rw [← add_sub_cancel (w837989 b) β, (w723628 h.w178655 _ _ l).1, (w723628 h'.w178655 _ _ l).1, mul_left_comm]
  exact congrArg _ (congrFun e b)

theorem w682678.v419109 : w682678 E θ θ a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem w682678.symm (p : w682678 E θ θ' a a') : w682678 E θ' θ a' a :=
  let ⟨c, u, v⟩ := p
  ⟨(c⁻¹ : k), inv_ne_zero u, by rw [v, inv_smul_smul₀ u]⟩

theorem w682678.trans {w498497} (p : w682678 E θ θ' a a') (q : w682678 E θ' w498497 a' b) : w682678 E θ w498497 a b :=
  let ⟨c, u, v⟩ := p
  let ⟨d, x, y⟩ := q
  ⟨c * d, mul_ne_zero u x, by rw [v, y, smul_smul]⟩

theorem w913558 {i j : ℕ} (h : 2 ^ i • a ∈ w829584 n) (l : i ≤ j) : 2 ^ j • a ∈ w829584 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem h _

theorem w157196.add (h : w157196 a) (h' : w157196 b) : w157196 (a + b) :=
  let ⟨i, u⟩ := h
  let ⟨j, v⟩ := h'
  ⟨i + j, by rw [smul_add]; exact add_mem (w913558 u le_self_add) (w913558 v le_add_self)⟩

theorem w157196.v480196 (h : w157196 a) : w157196 (-a) := h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

theorem w157196.smul (h : w157196 a) (m : ℕ) : w157196 (m • a) :=
  h.imp fun _ u => by rw [smul_comm]; exact nsmul_mem u m

theorem w921265 (h : w392597 E θ) (s : w467740 θ) (d : w157196 a) (x : (n → ℤ) × (n → ℤ)) :
    ∃ y, T E θ a ((4 : ℚ)⁻¹ • w662402 (x + 2 • y)) ≠ 0 := by
  obtain ⟨b, u, v⟩ := s (a + (4 : ℚ)⁻¹ • w662402 x) (d.add ⟨2, by
    convert w843930 x using 1
    module⟩)
  obtain ⟨y, hy⟩ := w230604.1 u
  refine ⟨y, mul_ne_zero (w506093 h.w178655 _) ?_⟩
  convert v using 2
  rw [two_smul, w948878, w948878, ← hy]
  module

theorem w001490 (x : (n → ℤ) × (n → ℤ)) : 4 • (4 : ℚ)⁻¹ • w662402 x ∈ w829584 n := by
  convert w843930 x using 1
  module

theorem w335718 (h : w702885 2 E θ) (A : w811617 n) (l : (n → ℤ) × (n → ℤ)) : ∃ c, c ≠ 0 ∧ ∀ x,
    T E θ (A + 2 • w662402 l) ((4 : ℚ)⁻¹ • w662402 x) = c * E (w419095 (w662402 x) (w662402 l)) * T E θ A ((4 : ℚ)⁻¹ • w662402 x) := by
  refine ⟨_, w506093 h ((2 • w662402 l).1 ⬝ᵥ (2 • w662402 l).2 + w419095 A (2 • w662402 l)), fun x => (w723628 h _ _ (nsmul_mem (w843930 l) 2)).2.trans ?_⟩
  congr 3
  simp only [w584172, map_smul, two_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem w482222 (h : w392597 E θ) (h' : w392597 E θ') (t : (2 : k) ≠ 0) {c c₀ : k} {x y z w : w811617 n}
    (p : ∀ b : w529675 n 4, T E θ (4 • (-(2 • a : w811617 n))) (w837989 b) = c * T E θ' (4 • (-(2 • a' : w811617 n))) (w837989 b))
    (o : ∀ b : w529675 n 4, T E θ 0 (w837989 b) = c₀ * T E θ' 0 (w837989 b)) (hx : 4 • x ∈ w829584 n) (hy : 4 • y ∈ w829584 n)
    (hz : 4 • z ∈ w829584 n) (hw : 4 • w ∈ w829584 n) (q : 2 • (x + y + z + -w) ∈ w829584 n) :
    T E θ (4 • a) x * T E θ (4 • a) y * T E θ (4 • a) z * T E θ (4 • a) w = c₀ ^ 3 * c *
      (T E θ' (4 • a') x * T E θ' (4 • a') y * T E θ' (4 • a') z * T E θ' (4 • a') w) := by
  obtain ⟨κ, ι, r⟩ := w404077 E ![x, y, z, -w] (fun j => by
    fin_cases j
    exacts [hx, hy, hz, show 4 • -w ∈ _ by rw [smul_neg]; exact neg_mem hw])
    (by rw [Fin.sum_univ_four]; exact q)
  have m : ∀ A : w811617 n, ∑ j, ![A, A, A, -A] j = 2 • A := fun A => by
    rw [Fin.sum_univ_four]
    change A + A + A + -A = _
    module
  have g : ∀ A : w811617 n, 4 • (-(2 • A : w811617 n)) = -(4 • A : w811617 n) - 4 • A := fun A => by module
  rw [g, g] at p
  generalize 4 • a = A at p ⊢
  generalize 4 • a' = A' at p ⊢
  have r₁ := r θ h _ _ (m A)
  have r₂ := r θ' h' _ _ (m A')
  simp only [Fin.prod_univ_four, cons_val, w651700 h.w178655, w651700 h'.w178655, sub_self, p, o] at r₁ r₂
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card n) t) ?_
  rw [r₁, mul_left_comm, r₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable (h : w392597 E θ) (h' : w392597 E θ') (t : (2 : k) ≠ 0) (s : w467740 θ) (s' : w467740 θ') (o : w682678 E θ θ' 0 0)
include h t s

theorem w682678.inj (d : w157196 a) (p : w682678 E θ θ a 0) : a ∈ w829584 n := by
  obtain ⟨j, hj⟩ := d
  induction j generalizing a with
  | zero => simpa using hj
  | succ j ih =>
  obtain ⟨l, hl⟩ := w230604.1 (ih (a := a + a) (by
    simpa using w682678.add h h t s s .v419109 ⟨_, hj⟩ ⟨_, hj⟩ p p) (by rwa [← two_smul ℕ, smul_smul]))
  obtain ⟨c, -, p⟩ := (w784665 h h).1 p
  obtain ⟨d, d₀, q⟩ := w335718 h.w178655 0 l
  rw [show 4 • a = 0 + 2 • w662402 l by rw [← hl]; module, smul_zero] at p
  have ev : ∀ x, d * E (w419095 (w662402 x) (w662402 l)) = c := fun x => by
    obtain ⟨y, u⟩ := w921265 h s (a := 0) ⟨0, by simp⟩ x
    rw [← mul_right_cancel₀ u ((q _).symm.trans (p _ (w001490 _))), show w419095 (w662402 (x + 2 • y)) (w662402 l) =
      w419095 (w662402 x) (w662402 l) + 2 * (y.1 ⬝ᵥ l.2 - y.2 ⬝ᵥ l.1 : ℤ) by
        simp [w419095, w662402, dotProduct, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
        ring, h.w178655.add, w289849 h.w178655, mul_one]
  have one : ∀ x (z : ℤ), w419095 (w662402 x) (w662402 l) = z → 2 ∣ z := fun x z e => by_contra fun u => by
    have := mul_left_cancel₀ d₀ ((ev x).trans (ev 0).symm)
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    rw [e, show w419095 (w662402 0) (w662402 l) = 0 by simp [w419095, w662402, dotProduct], w265309 h.w178655] at this
    push_cast at this
    rw [h.w178655.add, w289849 h.w178655, h.w178655.one] at this
    exact t (by linear_combination -this)
  choose u hu using fun i => one (0, Pi.single i (-1)) (l.1 i) (by
    simp [w419095, w662402, dotProduct, Pi.single_apply])
  choose v w573381 using fun i => one (Pi.single i 1, 0) (l.2 i) (by
    simp [w419095, w662402, dotProduct, Pi.single_apply])
  refine w230604.2 ⟨(u, v), ?_⟩
  ext i
  · have := congrFun (congrArg Prod.fst hl) i
    simp [w662402, hu] at this ⊢
    linarith
  · have := congrFun (congrArg Prod.snd hl) i
    simp [w662402, w573381] at this ⊢
    linarith

include h' s' o

theorem w682678.w755921 (d : w157196 a) (p : w682678 E θ θ' (2 • a) (2 • a')) :
    ∃ l, 2 • l ∈ w829584 n ∧ w682678 E θ θ' a (a' + l) := by
  obtain ⟨c, -, p⟩ := p.v480196 h h'
  obtain ⟨c₀, -, o⟩ := o
  obtain ⟨e, χ, e₀, χ₀, χ₁, χ₂, u⟩ := w507363 (w := c₀ ^ 3 * c)
    (z := fun x => T E θ (4 • a) ((4 : ℚ)⁻¹ • w662402 x)) (z' := fun x => T E θ' (4 • a') ((4 : ℚ)⁻¹ • w662402 x))
    (fun x y z w γ q => w482222 h h' t (congrFun p) (fun b => by
      simpa only [w972854, T, smul_zero, Pi.smul_apply, smul_eq_mul] using congrFun o b) (w001490 x) (w001490 y) (w001490 z) (w001490 w) (by
      have := congrArg w662402 q
      rw [two_smul] at this
      simp only [w948878] at this
      convert sub_mem (w843930 γ) (w843930 w) using 1
      linear_combination (norm := module) (2 : ℚ)⁻¹ • this)) (w921265 h s (d.smul 4))
  obtain ⟨l, hl⟩ := w628660 h.w178655 χ₀ χ₁ χ₂
  obtain ⟨f, f₀, q⟩ := w335718 h'.w178655 (4 • a') l
  refine ⟨(2 : ℚ)⁻¹ • w662402 l, by
    rw [show 2 • (2 : ℚ)⁻¹ • w662402 l = w662402 l by module]; exact w843930 l, (w784665 h h').2
    ⟨e / f, div_ne_zero e₀ f₀, fun β m => ?_⟩⟩
  obtain ⟨x, hx⟩ := w230604.1 m
  obtain rfl : β = (4 : ℚ)⁻¹ • w662402 x := by rw [← hx]; module
  rw [show 4 • (a' + (2 : ℚ)⁻¹ • w662402 l) = 4 • a' + 2 • w662402 l by module, q, ← hl]
  refine (u x).trans ?_
  field_simp

theorem w312109 (j : ℕ) : ∀ a : w811617 n, 2 ^ j • a ∈ w829584 n → ∃ a', 2 ^ j • a' ∈ w829584 n ∧ w682678 E θ θ' a a' := by
  induction j with
  | zero => exact fun a m => ⟨0, by simp, o.w443008 h h' (by simpa using m) (by simp)⟩
  | succ j ih =>
    intro a m
    obtain ⟨b, u, v⟩ := ih (2 • a) (by rwa [smul_smul])
    obtain ⟨b, rfl⟩ : ∃ b', b = 2 • b' := ⟨(2 : ℚ)⁻¹ • b, by module⟩
    obtain ⟨l, x, y⟩ := w682678.w755921 h h' t s s' o ⟨_, m⟩ v
    refine ⟨_, ?_, y⟩
    rw [pow_succ, mul_smul, smul_add, smul_add]
    exact add_mem u (nsmul_mem x _)

theorem w084086 (d : w157196 a) (d' : w157196 a') (d'' : w157196 b') (p : w682678 E θ θ' a a') (q : w682678 E θ θ' a b') :
    a' - b' ∈ w829584 n := by
  have := w682678.add h h' t s s' o d d.v480196 p (q.v480196 h h')
  rw [add_neg_cancel] at this
  rw [sub_eq_add_neg]
  exact (this.symm.trans o).inj h' t s' (d'.add d''.v480196)

theorem w101192 (j : ℕ) : ∃ A : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : w811617 n, 2 ^ j • a ∈ w829584 n →
    2 ^ j • w246276 A a ∈ w829584 n ∧ w682678 E θ θ' a (w246276 A a) := by
  let Γ : AddSubgroup (w811617 n × w811617 n) :=
    { carrier := {x | 2 ^ j • x.1 ∈ w829584 n ∧ 2 ^ j • x.2 ∈ w829584 n ∧ w682678 E θ θ' x.1 x.2}
      zero_mem' := ⟨by simp, by simp, o⟩
      add_mem' := fun u v => ⟨by simpa using add_mem u.1 v.1, by simpa using add_mem u.2.1 v.2.1,
        w682678.add h h' t s s' o ⟨_, u.1⟩ ⟨_, v.1⟩ u.2.2 v.2.2⟩
      neg_mem' := fun u => ⟨by simpa using u.1, by simpa using u.2.1, u.2.2.v480196 h h'⟩ }
  let ε : n ⊕ n → (n → ℤ) × (n → ℤ) := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)
  have w269440 : ∀ {a : w811617 n}, 2 ^ j • a ∈ w829584 n ↔ ∃ x, a = ((2 : ℚ) ^ j)⁻¹ • w662402 x := fun {a} =>
    w230604.trans (exists_congr fun x => by
      rw [eq_inv_smul_iff₀ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat])
  choose b b₁ b₂ using fun i => w312109 h h' t s s' o j _ (w269440.2 ⟨ε i, rfl⟩)
  choose z hz using fun i => w269440.1 (b₁ i)
  refine ⟨of fun i i' => Sum.elim (z i').1 (z i').2 i, fun a m => ?_⟩
  obtain ⟨x, rfl⟩ := w269440.1 m
  have := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.zsmul_mem
    (x := (((2 : ℚ) ^ j)⁻¹ • w662402 (ε i), b i)) ⟨w269440.2 ⟨_, rfl⟩, b₁ i, b₂ i⟩ (Sum.elim x.1 x.2 i)
  refine And.right (show (_, _) ∈ Γ from ?_)
  convert this using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, w662402, ε, w246276, hz, mulVec, dotProduct, Pi.single_apply,
    mul_comm, mul_left_comm, mul_assoc]

theorem w199536 (j : ℕ) : ∃ A B : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : w811617 n, 2 ^ j • a ∈ w829584 n →
    w246276 B (w246276 A a) - a ∈ w829584 n ∧ ∀ a', w157196 a' → (w682678 E θ θ' a a' ↔ a' - w246276 A a ∈ w829584 n) := by
  obtain ⟨A, hA⟩ := w101192 h h' t s s' o j
  obtain ⟨B, hB⟩ := w101192 h' h t s' s o.symm j
  refine ⟨A, B, fun a m => ?_⟩
  obtain ⟨u, v⟩ := hA a m
  obtain ⟨x, y⟩ := hB _ u
  exact ⟨w084086 h' h t s' s o.symm ⟨_, u⟩ ⟨_, x⟩ ⟨_, m⟩ y v.symm, fun a' d =>
    ⟨fun p => w084086 h h' t s s' o ⟨_, m⟩ d ⟨_, u⟩ p v, fun l => v.w443008 h h' (by simp) l⟩⟩

end w357067.K

end
