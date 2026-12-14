import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289)

namespace w895936

structure w456370 (A : v166225) (n : ℕ) where
  V : Type
  R : Type
  w091526 : Fintype V
  w121722 : DecidableEq V
  w020107 : Fintype R
  w821140 : DecidableEq R
  Z : V → v936915
  z : V → ℝ
  w : R → V → A.v129527
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] w456370.w091526 w456370.w121722 w456370.w020107 w456370.w821140

variable {A : v166225} {n : ℕ}

def w042321 (K : v479324 A n) (s : w456370 A n) (p : w354531 × (s.V → v936915)) : Prop :=
  w931289 (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.w765278 (Sum.elim s.Z p.2) (w286084 s.w s.w) (w272303 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    w113447 K.S (w272303 s.a s.a) 0 = √2 * w113447 K.S s.a 0

open Classical in
def v918387 (K : v479324 A n) (s : w456370 A n) : w354531 × (s.V → v936915) :=
  if h : ∃ p, w042321 K s p then h.choose else (1, s.Z)

theorem w782444 {K : v479324 A n} {s : w456370 A n} (h : ∃ p, w042321 K s p) :
    w042321 K s (v918387 K s) := by
  unfold v918387
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : v479324 A n) (s : w456370 A n) : w456370 A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  w091526 := inferInstance
  w121722 := inferInstance
  w020107 := inferInstance
  w821140 := inferInstance
  Z := Sum.elim s.Z (v918387 K s).2
  z := Sum.elim s.z s.z
  w := w286084 s.w s.w
  a := w272303 s.a s.a
  y := s.y ⊞₂ (v918387 K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def w767405 (K : v479324 A n) (s₀ : w456370 A n) : ℕ → w456370 A n
  | 0 => s₀
  | l + 1 => next K (w767405 K s₀ l)

structure w620518 (K : v479324 A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : w456370 A n) : Prop where
  w024166 : w931289 s.Z s.z 0
  size : ∀ α, K.w922789 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.w765278 s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.w485201 60 + 1)
  w361913 : s.c + 1 = 2 ^ (l + 1)
  gram : w113447 K.S s.a 0 = √2 ^ l * g

theorem w089393 {K : v479324 A n} (hK : K.w306008) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem w922101 {K : v479324 A n} (hK : K.w306008) (hD : w508206) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : w456370 A n} (hl : l < K.j₀) (I : w620518 K N g l s) :
    w620518 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := w089393 hK hl
    have h₂ := hK.w695891 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.w361913]
  obtain ⟨g', Z', w651147, hrep, w156420⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.w024166 I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := w782444 ⟨(g', Z'), w651147, hrep, w156420⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.w485201 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.w361913]
  · change w113447 K.S (w272303 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem w291401 {K : v479324 A n} (hK : K.w306008) (hD : w508206) {N : ℕ} {g : ℝ} {s₀ : w456370 A n}
    (h₀ : w620518 K N g 0 s₀) : ∀ l ≤ K.j₀, w620518 K N g l (w767405 K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => w922101 hK hD hl (w291401 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem w399857 {K : v479324 A n} (hK : K.w306008) (hM : w357589) (hB : w346647) (hR : w035077)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : w456370 A n} (hl : l ≤ K.j₀)
    (I : w620518 K N g l s) :
    K.w143539 (K.Q ^ 43) s.y ∧ w225675 s.y.w219048 ≤ √2 ^ l * g + 2 ^ l * (2 * K.w485201 60) := by
  have h₄ := w089393 hK hl
  have w175263 := hK.w695891 (i := 42) (j := 43) (by norm_num)
  have w813752 := hK.w695891 (i := 42) (j := 59) (by norm_num)
  have w235543 := hK.w695891 (i := 57) (j := 60) (by norm_num)
  have w810971 := I.w361913
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have w887369 := ((hB K hK).1 s.Z s.z 10 I.w024166 I.size hcard (by norm_num)).1
  have w254702 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c w887369 I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have w270717 := hK.w829988 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left w270717 h2
  have w032394 := I.err
  rw [I.gram] at w254702
  linarith [(abs_sub_le_iff.1 w254702).1]

end w895936

open w895936 in
theorem w306193 : w986132 := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y w651147 hsize hcard hrep
  let s₀ : w456370 A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.w485201 60, 1⟩
  have h₀ : w620518 K (K.Q ^ 15 * 2 ^ K.r) (w113447 K.S a 0) 0 s₀ :=
    ⟨w651147, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (w767405 K s₀ l).y, fun l => (v918387 K (w767405 K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact w399857 hK hM hB hR le_rfl hl (w291401 hK hD h₀ l hl)

end w439130.w906888.w682013.v992012
