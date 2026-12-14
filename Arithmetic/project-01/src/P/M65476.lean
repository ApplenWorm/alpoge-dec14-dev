import P.M46926
import P.M25865

namespace w595962

open Matrix w242173.K w123946 w892023 w217432 w357067 w357067.K

variable {L : w870640} [NumberField L] {e : w340002 →+* ℂ} {E : ℚ → w340002} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : w340002 →+* PadicAlgCl p} {a₀ : w811617 (Fin g)}

private theorem w785682 {α : Type} {f : α → ℝ} (w085608 : ∀ x, 0 ≤ f x) {a b c d u v : α} {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i => f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => w085608 _) fun i _ => by fin_cases i <;> simp [h]

private theorem w039572 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S) (e : y = x) : y ∈ S :=
  e ▸ h

section Size

variable {n : Type} [Fintype n] {f : w811617 n → ℝ} {m : ℝ} {t : w811617 n} (w085608 : ∀ a, 0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (w833144 : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ w264821.T n 3, f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include w085608 even w833144 m0

private theorem w878840 (w443008 : ∀ a, ∀ l ∈ w829584 n, f (a + l) = f a) (nine : ∀ b ∈ w264821.T n 9, f b ≤ m)
    (t₁ : t ∈ w264821.T n 9) (w188269 : f (3 • t) = m) (a' : w811617 n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ w264821.T n 3 → x ∈ w264821.T n 9 := fun h => w264821.w935568 (by decide) h
  classical
  obtain ⟨N, w314287, o⟩ := w974038 a'
  obtain ⟨a, a₁, a₂⟩ := w264821.v277216 (mul_ne_zero w314287 (by decide : 9 ≠ 0)) w443008
  refine (a₂ a' (w264821.w935568 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := w833144 a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ w264821.T n 9 → x ∈ w264821.T n (N * 9) := fun h => w264821.w935568 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (w188269 ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, w188269] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (w785682 w085608 ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_ (by positivity))
  linarith

omit [Fintype n] in
private theorem w846871 (le : ∀ a, f a ≤ m) (w188269 : f (3 • t) = m) (a b : w811617 n) (o : f b = m) :
    ∃ β ∈ w264821.T n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := w833144 a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, w188269] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (w785682 w085608 ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem v476605 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ w264821.T n 9, ∃ c, c - b ∈ w264821.T n 3 ∧ f c = m) {a x : w811617 n}
    {N : ℝ} (w382937 : ∀ y, y - a ∈ w264821.T n 9 → f y ≤ N) (hx : x ∈ w264821.T n 9) : f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ w264821.T n 3 → x ∈ w264821.T n 9 := fun h => w264821.w935568 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ w264821.T n 9, 3 • y = c - x := ⟨_, (w264821.w419854 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := w833144 (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ w264821.T n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ w264821.T n 9, f (x - (y - a) + β) ≤ N := fun x h => w382937 _
    (w039572 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (w785682 w085608 ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem w395185 {j : ℕ} (w443008 : ∀ a, ∀ l ∈ w829584 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ w829584 n ∧ f (a + x) ≠ 0) (nine : ∀ b ∈ w264821.T n 9, f b ≤ m)
    (top : ∀ b ∈ w264821.T n 9, ∃ c, c - b ∈ w264821.T n 3 ∧ f c = m) (a : w811617 n) :
    f a ≤ m ∧ ∃ b ∈ w264821.T n 3, f (a + b) = m := by
  obtain ⟨u, u₁, w188269⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ w264821.T n 9, 3 • t = u :=
    ⟨_, (w264821.w419854 three_ne_zero (sub_zero u ▸ u₁ : u ∈ w264821.T n 3) :), by module⟩
  have le := w878840 w085608 even w833144 m0 w443008 nine t₁ w188269
  have step := w846871 w085608 even w833144 m0 le w188269
  choose B B₁ B₂ using fun a => w264821.v277216 (n := n) (by decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, w443008 _ l hl]
  have w382937 : ∀ a x, x - a ∈ w264821.T n 9 → f x ≤ f (a + B a) := fun a x h => by simpa using B₂ a _ h
  have triple := fun a => v476605 w085608 even w833144 m0 le top (w382937 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ w829584 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero => exact fun a h => w188269 ▸ w382937 a _ (sub_mem (nsmul_mem t₁ 3) (w264821.w935568 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (w085608 _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((w085608 _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le (w382937 a _ ?_)
    exact w039572 (sub_mem (w264821.w935568 (by decide) b₁) (add_mem (B₁ x) t₁)) (by abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, w314287, o⟩ := w974038 a
    obtain ⟨c, c₁, c₂⟩ := w264821.v277216 w314287 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ w264821.T n 9 := nsmul_mem hl 9
      exact congrArg _ ((w382937 a _ (w039572 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (w382937 _ _ (w039572 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (w085608 _) (le_of_mul_le_mul_left ?_ (pos c))) (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁, (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem w201134 {b b' : w529675 (Fin g) 9} :
    (∃ t, w561525.up b' = w561525.up b + 3 • t) ↔ 3 • (w837989 b' - w837989 b) ∈ w829584 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z := fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [w136695.w230604, Prod.ext_iff, funext_iff, w561525.up, w837989, w136695.w662402, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Nat.cast_ofNat, k]

omit [NumberField L] in
theorem w402964 (t : p ≠ 3) : (∃ a₀, v527728 ι X.θ a₀) ↔ w080764 ι fun c => X.θ (w837989 c) := by
  have h := w973756 (X.w691979.w178655 3 (by decide)) ι
  have w443008 : ∀ a, ∀ l ∈ w829584 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.w443008 a l hl, norm_mul, w264821.w769824 h, one_mul]
  have red : ∀ x, 9 • x ∈ w829584 (Fin g) → ∃ d : w529675 (Fin g) 9, x - w837989 d ∈ w829584 (Fin g) ∧ ‖ι (X.θ x)‖ = ‖ι (X.θ (w837989 d))‖ :=
    fun x o => (w938414.w831976 (by decide) o).imp fun d l => ⟨l, by rw [← w443008 (w837989 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (w837989 b)).2
    obtain ⟨d, d₁, d₂⟩ := red (w837989 b + β) (smul_add 9 _ β ▸ add_mem (w938414.w454351 (by decide) b) (w234642 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (w201134 (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : w529675 (Fin g) 9 => ‖ι (X.θ (w837989 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (w837989 c))‖ := (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := w191950 X.w457948.sg (r := 3) (by decide) e X.w457948.w456816 ι
  refine ⟨w837989 c, fun z => by simp [z] at m0, w395185 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 w443008
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := w264821.w833144 h three_ne_zero (w417666 fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨w837989 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ w829584 _
    convert sub_mem (w201134.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end w595962
