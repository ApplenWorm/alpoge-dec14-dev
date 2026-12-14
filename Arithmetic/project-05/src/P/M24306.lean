import P.M70888

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix NumberField IntermediateField

def w080764 {p g : ℕ} [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p) (y : v892385 (Fin g) 9 →
    w687479) : Prop :=
  ∀ a b : v892385 (Fin g) 9, ∃ b' t, w881019 b' = w881019 b + 3 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

def v527728 {p g : ℕ} [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p) (θ : w882018 (Fin g) →
    w687479) (a₀ : w882018 (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ w429632 (Fin g) ∧
    ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def w702416 {K : w158202} (A : w440208 K) : Prop :=
  ∀ e g (F : w683817 A e g), ∃ k, ∃ X : v748001 g k _ _, F.v372544 X

structure w838412.w367364 {g k m : ℕ} (c : w838412 g k m) (K : w158202) (δ : w687479) :
    Prop where
  w442916 : ∀ l, w881019 l = 0 → ∀ a b : v892385 (Fin g) (16 * k),
    (∃ t, w881019 a = (16 * k / 9) • t) →
    (∃ t, w881019 b = (16 * k / 9) • t) →
      w500549 δ (c.table l a) (c.table l '' {b' | ∃ t,
        w881019 b' = w881019 b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    w881019 l = (16 * w019135 g k / 3) • (w881019 a + k • t) →
    ∀ i j, w655541 K δ (c.value i l / c.value j l)

end w595962

end

section

open w403962.v227629 w403962.w732699
namespace w595962

open Matrix

variable {L : w982096} [NumberField L] {e : w456366 →+* ℂ} {E : ℚ →
    w456366} {g p : ℕ} {X : w366926 L e E (Fin g)} [Fact p.Prime]
  {ι : w456366 →+* PadicAlgCl p} {a₀ : w882018 (Fin g)}

private theorem w785682 {α : Type} {f : α → ℝ} (w085608 : ∀ x, 0 ≤ f x) {a b c d u v : α}
    {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i =>
    f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => w085608 _) fun i _ => by fin_cases i <;> simp [h]

private theorem w039572 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S)
    (e : y = x) : y ∈ S :=
  e ▸ h

section Size
variable {n : Type} [Fintype n] {f : w882018 n → ℝ} {m : ℝ} {t : w882018 n} (w085608 : ∀ a,
    0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (w833144 : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ w042447 n 3,
    f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include w085608 even w833144 m0

private theorem w878840 (w443008 : ∀ a, ∀ l ∈ w429632 n,
    f (a + l) = f a) (nine : ∀ b ∈ w042447 n 9, f b ≤ m)
    (t₁ : t ∈ w042447 n 9) (w188269 : f (3 • t) = m) (a' : w882018 n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ w042447 n 3 → x ∈ w042447 n 9 :=
    fun h => w461145 (by decide) h
  classical
  obtain ⟨N, w314287, o⟩ := w418408.w182640 a'
  obtain ⟨a, a₁, a₂⟩ :=
    w483125 (mul_ne_zero w314287 (by decide : 9 ≠ 0)) w443008
  refine (a₂ a' (w461145 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := w833144 a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ w042447 n 9 → x ∈ w042447 n (N * 9) :=
    fun h => w461145 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (w188269 ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, w188269] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (w785682 w085608 ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_
    (by positivity))
  linarith

omit [Fintype n] in
private theorem w846871 (le : ∀ a, f a ≤ m) (w188269 : f (3 • t) = m) (a b : w882018 n)
    (o : f b = m) :
    ∃ β ∈ w042447 n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := w833144 a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, w188269] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (w785682 w085608 ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem v476605 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ w042447 n 9, ∃ c,
    c - b ∈ w042447 n 3 ∧ f c = m) {a x : w882018 n}
    {N : ℝ} (w382937 : ∀ y, y - a ∈ w042447 n 9 → f y ≤ N) (hx : x ∈ w042447 n 9) :
      f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ w042447 n 3 → x ∈ w042447 n 9 :=
    fun h => w461145 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ w042447 n 9, 3 • y = c - x :=
    ⟨_, (w800816 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := w833144 (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ w042447 n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ w042447 n 9, f (x - (y - a) + β) ≤ N := fun x h => w382937 _
    (w039572 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (w785682 w085608 ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem w395185 {j : ℕ} (w443008 : ∀ a, ∀ l ∈ w429632 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ w429632 n ∧
      f (a + x) ≠ 0) (nine : ∀ b ∈ w042447 n 9, f b ≤ m)
    (top : ∀ b ∈ w042447 n 9, ∃ c, c - b ∈ w042447 n 3 ∧
      f c = m) (a : w882018 n) :
    f a ≤ m ∧ ∃ b ∈ w042447 n 3, f (a + b) = m := by
  obtain ⟨u, u₁, w188269⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ w042447 n 9, 3 • t = u :=
    ⟨_, (w800816 three_ne_zero
      (sub_zero u ▸ u₁ : u ∈ w042447 n 3) :), by module⟩
  have le := w878840 w085608 even w833144 m0 w443008 nine t₁ w188269
  have step := w846871 w085608 even w833144 m0 le w188269
  choose B B₁ B₂ using fun a => w483125 (n := n) (by
    decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, w443008 _ l hl]
  have w382937 : ∀ a x, x - a ∈ w042447 n 9 → f x ≤ f (a + B a) :=
    fun a x h => by simpa using B₂ a _ h
  have triple := fun a => v476605 w085608 even w833144 m0 le top (w382937 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ w429632 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero =>
      exact fun a h =>
        w188269 ▸ w382937 a _ (sub_mem (nsmul_mem t₁ 3) (w461145 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (w085608 _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((w085608 _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le
      (w382937 a _ ?_)
    exact w039572 (sub_mem (w461145 (by decide) b₁) (add_mem (B₁ x) t₁)) (by
      abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, w314287, o⟩ := w418408.w182640 a
    obtain ⟨c, c₁, c₂⟩ :=
      w483125 w314287 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ w042447 n 9 := nsmul_mem hl 9
      exact congrArg _ ((w382937 a _ (w039572 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (w382937 _ _ (w039572 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (w085608 _) (le_of_mul_le_mul_left ?_ (pos c)))
      (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁,
    (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem w557628 {b b' : v892385 (Fin g) 9} :
    (∃ t, w881019 b' = w881019 b + 3 • t) ↔
      3 • (w560311 b' - w560311 b) ∈ w429632 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z :=
    fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [w894262, Prod.ext_iff, funext_iff, w881019,
    w560311, w134191, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Nat.cast_ofNat, k]

omit [NumberField L] in
theorem w402964 (t : p ≠ 3) : (∃ a₀, v527728 ι X.θ a₀) ↔ w080764 ι fun c =>
    X.θ (w560311 c) := by
  have h := w785827 (X.w691979.w178655 3 (by decide)) ι
  have w443008 : ∀ a, ∀ l ∈ w429632 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.w443008 a l hl, norm_mul, w371296 h, one_mul]
  have red : ∀ x, 9 • x ∈ w429632 (Fin g) → ∃ d : v892385 (Fin g) 9,
    x - w560311 d ∈ w429632 (Fin g) ∧
    ‖ι (X.θ x)‖ = ‖ι (X.θ (w560311 d))‖ :=
    fun x o => (w559830 (by decide) o).imp fun d l => ⟨l, by
      rw [← w443008 (w560311 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (w560311 b)).2
    obtain ⟨d, d₁, d₂⟩ :=
      red (w560311 b + β) (smul_add 9 _ β ▸ add_mem (w664965 (by
        decide) b) (w116467 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (w557628 (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : v892385 (Fin g) 9 => ‖ι (X.θ (w560311 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (w560311 c))‖ :=
    (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := w438219 X.w457948.sg (r := 3) (by decide) e X.w457948.w456816 ι
  refine ⟨w560311 c, fun z => by
    simp [z] at m0, w395185 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 w443008
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := w882883 h three_ne_zero
      (w024437 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨w560311 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ w429632 _
    convert sub_mem (w557628.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end w595962

end

section

open w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

open Matrix

variable {L : w982096} [NumberField L] {e : w456366 →+* ℂ} {E : ℚ →
    w456366} {g p : ℕ} {X : w366926 L e E (Fin g)} [Fact p.Prime]
  {ι : w456366 →+* PadicAlgCl p} {a₀ : w882018 (Fin g)}

omit [NumberField L] in
theorem v527728.v305604 (h : v527728 ι X.θ a₀) (t : p ≠ 3) {a a' : w882018 (Fin g)} {N : ℕ}
    (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ w429632 _) {κ : w456366} (k : ∀ b,
      ‖ι (w880829 9 E X.θ a b - κ * w880829 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ w429632 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w227741 ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R :=
    ⟨E s, (hR _).2 (w418408.w651928 (w418408.w465632 X.w457948) s).le⟩
  let ϑ (c : w882018 (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have w178655 : w282979 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    w282979.v074346 (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.w691979.w178655 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : w388622 3 fun c => ρ (ϑ c) :=
    fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : w908955 fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.w457948.ex, w244397]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : w882018 (Fin g) → v892385 (Fin g) 9 → R,
      (∀ c b, w880829 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b,
        w880829 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (w126535 (w560311 b) (9 • c)) * ϑ (9 • c + w560311 b),
      fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [w880829, hθ (9 • c + w560311 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have w305471 (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : w227298 3 (w880829 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) :=
    w682251 w178655 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (w305471 b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := w185420 law (a := a) (a' :=
    a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (w305471 b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact w082570 w178655 Nat.prime_three three supp prim
    (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem w745262 {τ : w558530 L} (f : w913578 X.Φ τ (2 * 9 ^ 2))
    {a a' : w882018 (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : w456366, ∀ b, τ.1 (w880829 9 E X.θ a b) = c * w880829 9 E X.θ a' b := by
  have h := X.w691979.w178655 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := w418408.w342789 a
  obtain ⟨U, u₁, w188269, u₃⟩ := w620900 X.w691979 τ (N := 2 * 9 ^ 2 * m) (by
    positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ w429632 _ :=
    w116467 (dvd_mul_left _ _) hm
  have w := w102574 h nine a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((w188269 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := w664965 nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := w149068 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • w560311 b ∈ w429632 _ :=
    w116467 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ w429632 _ :=
    smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [w880829, w880829, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.w443008 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (E (w126535 (w560311 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [w735552, map_add, LinearMap.add_apply]
  linear_combination w249457 y (9 • U a)

theorem v527728.w073952 (h : v527728 ι X.θ a₀) (t : p ≠ 3) {τ : w558530 L}
    (f : w171965 ι 1 τ.1) (fx : w913578 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : w913578 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := w745262 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2
    (h.v305604 t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero,
      sub_zero]
  have := f (w880829 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, w880829, map_mul, norm_mul,
      w418408.w651928 (w418408.w465632 X.w457948), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul,
    map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem w516952 {τ : w558530 L} {A : ℕ} (hA : A ≠ 0)
    (h₁ : w913578 X.Φ τ A)
    (h₂ : ∀ j, w913578 X.Φ τ (3 ^ j)) (j : ℕ) : w913578 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := w137061 (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem w853522 (t : p ≠ 3) (u : ∀ τ : w558530 L, w171965 ι 1 τ.1 → ∀ j,
    w913578 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ w429632 _ ∧ v527728 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, w382937⟩ :=
    (w785827 (X.w691979.w178655 3 (by decide)) ι).w867175 (by
      decide)
    (w024437 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (w438219 X.w457948.sg (by decide) e X.w457948.w456816 ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := w321424 X.w691979 (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := w076701 ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := w877358.w995603 K p ι (X.θ a) fun σ hσ =>
        w604087 X.w691979 (g := v243971 le σ) (m := N * 3 ^ j) (by
          positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact w516952 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (w382937 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end w595962

end
