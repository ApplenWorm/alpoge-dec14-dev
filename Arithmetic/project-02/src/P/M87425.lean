import Mathlib

noncomputable section

namespace w439130.w618655

class v074912 (α : Type) where
  sz : α → ℕ

export v074912 (sz)

instance : v074912 ℕ := ⟨id⟩
instance : v074912 ℤ := ⟨Int.natAbs⟩
instance : v074912 ℝ := ⟨fun x => ⌈|x|⌉₊⟩
instance : v074912 Unit := ⟨fun _ => 0⟩
instance {α β : Type} [v074912 α] [v074912 β] : v074912 (α × β) := ⟨fun p => sz p.1 + sz p.2⟩
instance {α : Type} [v074912 α] {J : α → Type} : v074912 (Σ a, J a) := ⟨fun p => sz p.1⟩
instance {α : Type} [v074912 α] {p : α → Prop} : v074912 (Subtype p) := ⟨fun a => sz a.1⟩

variable {α β γ : Type} [v074912 α] [v074912 β] [v074912 γ]

@[fun_prop]
def w733139 (f : α → β) : Prop := ∃ B : ℕ → ℕ, Computable B ∧ Monotone B ∧ ∀ a, sz (f a) ≤ B (sz a)

def w133511 (J : α → Type) : Prop := (∀ a, Finite (J a)) ∧ w733139 fun a => Nat.card (J a)

def w467944 {σ : Type} (p : MvPolynomial σ ℤ) : ℕ := p.totalDegree + ∑ m ∈ p.support, (p.coeff m).natAbs

@[simp] theorem w214079 (n : ℕ) : sz n = n := rfl
theorem w073472 (n : ℤ) : sz n = n.natAbs := rfl
theorem w988262 (x : ℝ) : sz x = ⌈|x|⌉₊ := rfl
@[simp] theorem w221352 (p : α × β) : sz p = sz p.1 + sz p.2 := rfl
@[simp] theorem w628040 {J : α → Type} (p : Σ a, J a) : sz p = sz p.1 := rfl
theorem w497525 (x : ℝ) : |x| ≤ (sz x : ℕ) := Nat.le_ceil _
theorem w569993 {x : ℝ} {n : ℕ} : sz x ≤ n ↔ |x| ≤ n := Nat.ceil_le

theorem w465989 {B : ℕ → ℕ} (h : Computable B) : Computable fun n => ∑ i ∈ Finset.range (n + 1), B i := by
  have : Computable fun n : ℕ => (Nat.rec (B 0) (fun i s => s + B (i + 1)) n : ℕ) :=
    Computable.nat_rec Computable.id (Computable.const (B 0))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine this.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

namespace w733139

theorem v350086 {f : α → β} {B : ℕ → ℕ} (h : Computable B) (le : ∀ a, sz (f a) ≤ B (sz a)) : w733139 f :=
  ⟨_, w465989 h, fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)), fun a =>
    (le a).trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))⟩

theorem w366159 {B : ℕ → ℕ} (h : Computable B) : w733139 B := v350086 h fun _ => le_rfl

theorem w614719 {f : α → β} {g : α → γ} (h : w733139 g) (le : ∀ a, sz (f a) ≤ sz (g a)) : w733139 f :=
  let ⟨B, c, m, b⟩ := h; ⟨B, c, m, fun a => (le a).trans (b a)⟩

theorem v558824 {f g : α → ℕ} (h : w733139 g) (le : ∀ a, f a ≤ g a) : w733139 f := h.w614719 le

theorem w610863 {f g : α → ℝ} (h : w733139 g) (le : ∀ a, |f a| ≤ g a) : w733139 f :=
  h.w614719 fun a => Nat.ceil_mono ((le a).trans (le_abs_self _))

@[fun_prop] theorem id' : w733139 fun a : α => a := ⟨id, Computable.id, monotone_id, fun _ => le_rfl⟩

@[fun_prop] theorem const (b : β) : w733139 fun _ : α => b :=
  ⟨fun _ => sz b, Computable.const _, monotone_const, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f (g a) :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B (B' n), c.comp c', m.comp m', fun a => (b _).trans (m (b' a))⟩

@[fun_prop] theorem size {f : α → β} (h : w733139 f) : w733139 fun a => sz (f a) := h

@[fun_prop] theorem v206528 {f : α → β × γ} (h : w733139 f) : w733139 fun a => (f a).1 := h.w614719 fun _ => Nat.le_add_right _ _

@[fun_prop] theorem snd {f : α → β × γ} (h : w733139 f) : w733139 fun a => (f a).2 := h.w614719 fun _ => Nat.le_add_left _ _

@[fun_prop] theorem add {f g : α → ℕ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a + g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n + B' n, Primrec.nat_add.to_comp.comp c c', m.add m', fun a => Nat.add_le_add (b a) (b' a)⟩

@[fun_prop] theorem v908891 {f : α → β} {g : α → γ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => (f a, g a) :=
  hf.size.add hg.size

@[fun_prop] theorem v754757 {J : β → Type} {f : α → Σ b, J b} (h : w733139 f) : w733139 fun a => (f a).1 := h

theorem w734068 {J : β → Type} {f : α → β} (h : w733139 f) (j : ∀ a, J (f a)) :
    w733139 fun a => (⟨f a, j a⟩ : Σ b, J b) := h

@[fun_prop] theorem val {p : β → Prop} {f : α → Subtype p} (h : w733139 f) : w733139 fun a => (f a).1 := h

@[fun_prop] theorem mul {f g : α → ℕ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a * g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n * B' n, Primrec.nat_mul.to_comp.comp c c', m.mul' m', fun a => Nat.mul_le_mul (b a) (b' a)⟩

@[fun_prop] theorem pow {f g : α → ℕ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a ^ g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  have le {x y x' y' : ℕ} (h : x ≤ x' + 1) (h' : y ≤ y') : x ^ y ≤ (x' + 1) ^ y' :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h')
  ⟨fun n => (B n + 1) ^ B' n, (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.succ.comp c) c',
    fun _ _ h => le (Nat.succ_le_succ (m h)) (m' h), fun a => le ((b a).trans (Nat.le_succ _)) (b' a)⟩

@[fun_prop] theorem v121055 {f g : α → ℕ} (hf : w733139 f) : w733139 fun a => f a - g a := hf.v558824 fun _ => Nat.sub_le _ _

@[fun_prop] theorem v964276 {f g : α → ℕ} (hf : w733139 f) : w733139 fun a => f a / g a := hf.v558824 fun _ => Nat.div_le_self _ _

@[fun_prop] theorem max {f g : α → ℕ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => max (f a) (g a) :=
  (hf.add hg).v558824 fun _ => by omega

@[fun_prop] theorem v038148 {f : α → ℕ} (hf : w733139 f) : w733139 fun a => (f a).factorial :=
  (hf.pow hf).v558824 fun _ => Nat.factorial_le_pow _

@[fun_prop] theorem v508012 {f : α → ℕ} (hf : w733139 f) : w733139 fun a => (f a : ℝ) :=
  hf.w614719 fun _ => w569993.2 (by simp)

@[fun_prop] theorem w163916 {f : α → ℕ} (hf : w733139 f) : w733139 fun a => (f a : ℤ) := hf

@[fun_prop] theorem w410809 {f : α → ℤ} (hf : w733139 f) : w733139 fun a => -f a :=
  hf.w614719 fun _ => (Int.natAbs_neg _).le

@[fun_prop] theorem v813651 {f : α → ℤ} (hf : w733139 f) : w733139 fun a => (f a).natAbs := hf

@[fun_prop] theorem v365686 {f : α → ℝ} (hf : w733139 f) : w733139 fun a => ⌈f a⌉₊ :=
  hf.w614719 fun a => Nat.ceil_mono (le_abs_self (f a))

@[fun_prop] theorem v146156 {f : α → ℝ} (hf : w733139 f) : w733139 fun a => |f a| := hf.w614719 fun _ => by simp [w988262]

@[fun_prop] theorem v480196 {f : α → ℝ} (hf : w733139 f) : w733139 fun a => -f a := hf.w614719 fun _ => by simp [w988262]

@[fun_prop] theorem w896357 {f g : α → ℝ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a + g a :=
  (hf.size.add hg.size).w614719 fun _ => w569993.2 ((abs_add_le _ _).trans (by
    simpa using add_le_add (w497525 _) (w497525 _)))

@[fun_prop] theorem w379767 {f g : α → ℝ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a - g a := by
  simpa [sub_eq_add_neg] using hf.w896357 hg.v480196

@[fun_prop] theorem w284828 {f g : α → ℝ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a * g a :=
  (hf.size.mul hg.size).w614719 fun _ => w569993.2 (by
    simpa [abs_mul] using mul_le_mul (w497525 _) (w497525 _) (abs_nonneg _) (Nat.cast_nonneg _))

@[fun_prop] theorem w980056 {f : α → ℝ} {g : α → ℕ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a ^ g a :=
  (hf.size.pow hg).w614719 fun _ => w569993.2 (by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (w497525 _) _)

@[fun_prop] theorem w534042 {f g : α → ℝ} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => Max.max (f a) (g a) :=
  (hf.v146156.w896357 hg.v146156).w610863 fun _ => (abs_max_le_max_abs_abs).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

@[fun_prop] theorem exp {f : α → ℝ} (hf : w733139 f) : w733139 fun a => Real.exp (f a) :=
  ((const (Real.exp 1)).w980056 hf.size).w610863 fun a => by
    rw [Real.abs_exp, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (w497525 _))

@[fun_prop] theorem v136153 {f : α → ℝ} (hf : w733139 f) (c : ℝ) : w733139 fun a => f a / c := hf.w284828 (const c⁻¹)

theorem w719158 {f : α → ℕ} (hf : w733139 f) : w733139 fun a => Real.log (f a) :=
  hf.v508012.w610863 fun a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)

theorem v222264 {f : α → ℝ} (hf : w733139 f) (hi : w733139 fun a => (f a)⁻¹) : w733139 fun a => Real.log (f a) :=
  (hf.v146156.w896357 hi.v146156).w610863 fun a => by
    have h1 := Real.log_le_self (abs_nonneg (f a))
    have h2 := Real.log_le_self (abs_nonneg (f a)⁻¹)
    rw [Real.log_abs] at h1 h2
    rw [Real.log_inv] at h2
    have := abs_nonneg (f a)
    have := abs_nonneg (f a)⁻¹
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem v656763 {J : α → Type} {f : (Σ a, J a) → β} (h : w733139 f) :
    ∃ c : α → ℕ, w733139 c ∧ ∀ a j, sz (f ⟨a, j⟩) ≤ c a :=
  let ⟨B, c, m, b⟩ := h; ⟨fun a => B (sz a), ⟨B, c, m, fun _ => le_rfl⟩, fun a j => b ⟨a, j⟩⟩

theorem bound {f : α → ℝ} (h : w733139 f) : ∃ B : ℕ → ℕ, w733139 B ∧ Monotone B ∧ ∀ a, |f a| ≤ B (sz a) :=
  let ⟨B, c, m, b⟩ := h; ⟨B, w366159 c, m, fun a => w569993.1 (b a)⟩

theorem iterate {G : ℕ → ℕ} (h : w733139 G) : ∃ H : ℕ → ℕ, w733139 H ∧ Monotone H ∧ ∀ (x : ℕ → ℕ) (n b : ℕ), n ≤ b → x 0 ≤ b →
    (∀ i < n, ∃ c ≤ x i + b, x (i + 1) ≤ G c) → x n ≤ H b := by
  obtain ⟨B, c, m, le⟩ := h
  let F : ℕ → ℕ → ℕ := fun b n => Nat.rec b (fun _ s => s + B (s + b)) n
  have cF : Computable fun b => F b b := Computable.nat_rec Computable.id Computable.id
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (c.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst))).to₂
  obtain ⟨H, cH, w883187, w844682⟩ := w366159 cF
  refine ⟨H, w366159 cH, w883187, fun x n b hn h0 hs => le_trans ?_ (w844682 b)⟩
  have mono : Monotone (F b) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
  refine le_trans ?_ (mono hn)
  clear hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := hs n (Nat.lt_succ_self n)
    have := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact h2.trans ((le c).trans ((m (h1.trans (Nat.add_le_add_right this b))).trans (Nat.le_add_left _ _)))

end w733139

namespace w133511
variable {J J' : α → Type}

theorem fin {n : α → ℕ} (h : w733139 n) : w133511 fun a => Fin (n a) := ⟨fun _ => inferInstance, by simpa using h⟩

theorem const (ι : Type) [Finite ι] : w133511 fun _ : α => ι := ⟨fun _ => inferInstance, .const _⟩

theorem comp (h : w133511 J) {f : β → α} (hf : w733139 f) : w133511 fun b => J (f b) := ⟨fun _ => h.1 _, h.2.comp hf⟩

theorem v626692 (h : w133511 J) (e : ∀ a, J' a → J a) (he : ∀ a, Function.Injective (e a)) : w133511 J' :=
  have := h.1; ⟨fun a => .of_injective _ (he a), h.2.v558824 fun a => Nat.card_le_card_of_injective _ (he a)⟩

theorem v377830 (h : w133511 J) (p : ∀ a, J a → Prop) : w133511 fun a => {j // p a j} :=
  h.v626692 (fun _ j => j.1) fun _ => Subtype.val_injective

theorem v227210 (h : w133511 J) (h' : w133511 J') : w133511 fun a => J a × J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.mul h'.2⟩

theorem v078602 (h : w133511 J) (h' : w133511 J') : w133511 fun a => J a ⊕ J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.add h'.2⟩

theorem option (h : w133511 J) : w133511 fun a => Option (J a) :=
  have := h.1; ⟨fun _ => inferInstance, by simpa using h.2.add (.const 1)⟩

theorem v078046 (h : w133511 J) (h' : w133511 J') : w133511 fun a => J a → J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa [Nat.card_fun] using h'.2.pow h.2⟩

theorem v735358 (h : w133511 J) : w133511 fun a => Finset (J a) :=
  (h.v078046 (const Prop)).v626692 (fun _ s j => j ∈ s) fun _ _ _ e => Finset.ext fun j => iff_of_eq (congrFun e j)

theorem v754757 (h : w133511 J) {I : ∀ a, J a → Type} (h' : w133511 fun p : Σ a, J a => I p.1 p.2) : w133511 fun a => Σ j, I a j := by
  have := h.1
  have f : ∀ a j, Finite (I a j) := fun a j => h'.1 ⟨a, j⟩
  obtain ⟨c, w525304, hc⟩ := h'.2.v656763
  refine ⟨fun _ => inferInstance, (h.2.mul w525304).v558824 fun a => ?_⟩
  have := Fintype.ofFinite (J a)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hc a j).trans (by simp)

end w133511

example (f : ℕ × ℝ → ℝ) (hf : w733139 f) : w733139 fun p : ℕ × ℕ × ℝ => f (p.1 ^ 2 + p.2.1, p.2.2 * (p.1 + 1)) + 3 * p.1 := by
  fun_prop

end w439130.w618655
