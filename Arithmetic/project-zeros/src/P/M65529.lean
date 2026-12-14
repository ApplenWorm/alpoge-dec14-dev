module

public import P.M19417

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

section Defs
variable {K : Type} [Field K] {W : w058570 K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (w131897 → ZMod q) → W.M.F)

def w916375 (X : w131897 → ZMod q) (E : w131897 → ZMod P) : W.M.F := ρ • yo (v156606 X fun ω => -w136914 E ω) ⊞₂ l • w851296 W X
open Classical in
def w654339 (E : w131897 → ZMod P) : W.M.F :=
  if h : ∃ X : w131897 → ZMod q, w369767 (v908891 X E) then w831599 E (w916375 l ρ yo h.choose E) else 0

private theorem w316627 {Δ : Type} {X : w131897 → ZMod q} {A : w131897 → Δ} (hX : w369767 X) (hi : Indep X A)
    (f : Δ → ℤ) : w369767 (v156606 X fun ω => f (A ω)) ∧ Indep (v156606 X fun ω => f (A ω)) A :=
  hi.w381272 hX fun c => Equiv.addRight (f c : ZMod q)

private theorem w779928 {m : ℕ} (E : w131897 → ZMod m) : w704569 (fun ω => -w136914 E ω) E :=
  fun ω ω' e => by simp only [w136914]; rw [e]

omit [NeZero q] in
private theorem w013756 {Δ : Type} {X : w131897 → ZMod q} {Z : w131897 → Δ} {V : w131897 → ℤ} (hV : w704569 V Z) :
    w704569 (v156606 X V) (v908891 X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [v156606, h₁, hV ω ω' h₂]

private theorem w009854 {Δ Θ : Type} [AddCommGroup Θ] (Z : w131897 → Δ) (G : w131897 → Θ) (c : Δ → Θ) :
    w704569 (v908891 Z fun ω => G ω + c (Z ω)) (v908891 Z G) ∧
      w704569 (v908891 Z G) (v908891 Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [v908891, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [v908891, h₁, h₂]

private theorem w043498 {X : w131897 → ZMod q} {E E' S : w131897 → ZMod P} (hX : w369767 X)
    (hi : Indep X (v908891 E E'))
    (hS : w369767 S ∧ Indep S E') (hf : w704569 S (v908891 E E')) : w369767 (v908891 X S) ∧ Indep E' (v908891 X S) :=
  ⟨w250976.2 ⟨hX, hS.1, hi.mono (w656511 X) hf⟩,
    (Indep.v084743 (hi.mono (w656511 X) (w810160 (w240671 E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : w131897 → ZMod q} {E : w131897 → ZMod P}
theorem w121644 (hu : w369767 (v908891 X E)) : w369767 (v156606 X fun ω => -w136914 E ω) :=
  (w316627 (w063112.w812984 hu) (w250976.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem w521720 (hu : w369767 (v908891 X E)) :
    v050344 (v908891 X E) (ρ • yo (v156606 X fun ω => -w136914 E ω)) ∧ v050344 (v908891 X E) (l • w851296 W X) :=
  ⟨w630077 hy (w121644 hu) (w013756 (w779928 E)) ρ,
    w979112 ((w866599 (w063112.w812984 hu).1).mono (w918754 X E)) l⟩

theorem w640057 (hu : w369767 (v908891 X E)) (g : w328301) :
    g • w916375 l ρ yo X E = w916375 l ρ yo (w205776 g X) (w205776 g E) := by
  rw [w916375, w916375, w497732, smul_comm g ρ, hy g _ (w121644 hu), smul_comm g l,
    w700113 g (w063112.w812984 hu).1]
  rfl

theorem w590803 (hu : w369767 (v908891 X E)) : v050344 (v908891 X E) (w916375 l ρ yo X E) :=
  w005887 (w521720 l ρ hy hu).1 (w521720 l ρ hy hu).2

theorem w306526 (hu : w369767 (v908891 X E)) : w654339 l ρ yo E = w831599 E (w916375 l ρ yo X E) := by
  have ex : ∃ X' : w131897 → ZMod q, w369767 (v908891 X' E) := ⟨X, hu⟩
  rw [w654339, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : w205776 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc w831599 E (w916375 l ρ yo ex.choose E) = w831599 E (g • w916375 l ρ yo X E) := by
        rw [w640057 l ρ hy hu g, hE,
          show w205776 g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • w831599 E (w916375 l ρ yo X E) := by rw [w622988, hE]
    _ = w831599 E (w916375 l ρ yo X E) := w348128 E _ g hE

theorem w624666 : Eqv (w654339 l ρ yo : (w131897 → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := w264918 (ZMod q) hE.1
  have hu : w369767 (v908891 X E) := w250976.2 ⟨hX, hE, hi⟩
  rw [w306526 l ρ hy hu, w622988, w640057 l ρ hy hu g]
  exact (w306526 l ρ hy (X := w205776 g X) (E := w205776 g E) (hu.w205776 g)).symm

theorem w928251 [W.IsDense] {Γ : Type} {Z : w131897 → Γ} (hu : w369767 (v908891 X E))
    (hi : Indep Z (v908891 X E)) {a : W.M.F}
    (hN : w521195 a) (ha : v050344 Z a) : a ⊞₂ w654339 l ρ yo E = w831599 (v908891 Z E) (a ⊞₂ w916375 l ρ yo X E) := by
  rw [w306526 l ρ hy hu, w680648 hi (w240671 X E) hN ha (w590803 l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : v298554 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (w131897 → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : w286200 T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem w121554 (E : w131897 → ZMod (p ^ n)) (ω : w131897) :
    (0 : ℝ) ≤ w136914 E ω ∧ (w136914 E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [w136914, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem v049081 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem w752852 (E E' : w131897 → ZMod (p ^ n)) (s : ℤ) : w704569 (v642264 E E' s) (v908891 E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [v642264, h₁, h₂]

omit [Fact p.Prime] in
private theorem w115697 (s : ℤ) {E E' : w131897 → ZMod (p ^ n)} (hu : w369767 (v908891 E E')) {X : w131897 → ZMod q}
    (hX : w369767 X) (hi : Indep X (v908891 E E')) :
    w369767 (v908891 X (v642264 E E' s)) ∧ Indep E' (v908891 X (v642264 E E' s)) :=
  w043498 (S := v642264 E E' s) hX hi ((w250976.1 hu).2.2.w381272 (w063112.w812984 hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (w752852 E E' s)

include hy in
private theorem w735349 (s : ℤ) {E E' : w131897 → ZMod (p ^ n)} {X X' : w131897 → ZMod q}
    (h₁ : w369767 (v908891 X (v642264 E E' s)) ∧ Indep E' (v908891 X (v642264 E E' s)))
    (h₂ : w369767 (v908891 X' E) ∧ Indep E' (v908891 X' E)) {a : W.M.F} (hN : w521195 a) (ha : v050344 E' a) :
    dist (a ⊞₂ w654339 l ρ yo (v642264 E E' s)) (a ⊞₂ w654339 l ρ yo E) ≤
      dist (a ⊞₂ w916375 l ρ yo X (v642264 E E' s)) (a ⊞₂ w916375 l ρ yo X' E) := by
  have h := w009854 E' E fun e => (s : ZMod (p ^ n)) * e
  rw [w928251 l ρ hy h₁.1 h₁.2 hN ha, w928251 l ρ hy h₂.1 h₂.2 hN ha,
    w542026 (Z := v908891 E' (v642264 E E' s)) h.1 h.2]
  exact w207485 _ _ _

include hj hP hm

omit [W.IsDense] in
theorem w990562 {Δ : Type} {X : w131897 → ZMod q} {A : w131897 → Δ} {V : w131897 → ℤ} {E : w131897 → ZMod (p ^ n)}
    (hX : w369767 X) (hi : Indep X A) (hV : w704569 V A) (hE : w704569 E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (v156606 X fun ω => V ω - w136914 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (w656511 X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - w136914 E ω = V ω' - w136914 E ω'
    rw [hV ω ω' e, w136914, w136914, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - w136914 E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, w136914, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := w121554 E ω
    have := size ω
    have := v049081 (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem w137476 {s : ℕ} (hs : s ≤ p) {E E' : w131897 → ZMod (p ^ n)} {Y : w131897 → ZMod q}
    (hY : w369767 Y) (hi : Indep Y (v908891 E E')) :
    dist (yo (v156606 Y fun ω => (w136914 E ω + s * w136914 E' ω) - w136914 (v642264 E E' s) ω)) (yo Y) ≤ δ := by
  refine w990562 hj hP hm hY hi (fun ω ω' e => ?_) (w752852 E E' s) (fun ω => by simp [w136914, v642264])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [w136914, h₁, h₂]
  · have := w121554 E ω
    have h' := w121554 E' ω
    have : (s : ℝ) * w136914 E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := v049081 (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem w058920 : w838105 (ρ * δ) (w654339 l ρ yo : (w131897 → ZMod (p ^ n)) → W.M.F) fun E => l • w851296 W E := by
  intro E E' hu
  obtain ⟨X, hX, w598021⟩ := w264918 (ZMod q) hu.1
  obtain ⟨-, w745764, w004449⟩ := w250976.1 hu
  have h₂ : w369767 (v156606 X fun ω => -w136914 E' ω) ∧ Indep (v156606 X fun ω => -w136914 E' ω) (v908891 E E') :=
    w316627 hX w598021 fun c => -(c.2.val : ℤ)
  have hY : w369767 (v156606 (v156606 X fun ω => -w136914 E' ω) fun ω => -w136914 E ω) ∧
      Indep (v156606 (v156606 X fun ω => -w136914 E' ω) fun ω => -w136914 E ω) (v908891 E E') :=
    w316627 h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := w115697 1 hu hX w598021
  have p₂ := w043498 h₂.1 h₂.2 ⟨w063112.w812984 hu, w004449⟩ (w918754 E E')
  have w173738 : w521195 (l • w851296 W E') := (w386961 w745764.1).smul l
  have fa : v050344 E' (l • w851296 W E') := w979112 (w866599 w745764.1) l
  have h := w009854 E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = v642264 E E' 1 from funext fun ω => by simp [v642264],
    w661912 _ (l • w851296 W E'), w661912 _ (l • w851296 W E')]
  refine (w735349 hy l ρ 1 p₁ p₂ w173738 fa).trans ?_
  have f₁ := w521720 l ρ hy p₁.1
  have f₂ := w521720 l ρ hy p₂.1
  rw [w916375, w916375, w867783 p₁.2 w173738 fa f₁.1 f₁.2, w867783 p₂.2 w173738 fa f₂.1 f₂.2, ← w658576, ← w658576,
    ← (w878789 (p₁.2.mono (w656511 E') (w918754 _ _))).1,
    ← (w878789 (p₂.2.mono (w656511 E') (w918754 _ _))).1, w715882 h.2 h.1]
  refine (w834225 _ _ _).trans ?_
  rw [w903466.v039638]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert w137476 hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [v156606]
  push_cast
  ring

theorem w728403 {E E' : w131897 → ZMod (p ^ n)} (hu : w369767 (v908891 E E')) :
    dist (ρ • w999028 η lam • T.G j E' ⊞₂ w654339 l ρ yo (v642264 E E' p))
      (ρ • w999028 η lam • T.G j E' ⊞₂ w654339 l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, w598021⟩ := w264918 (ZMod q) hu.1
  obtain ⟨-, w745764, w004449⟩ := w250976.1 hu
  have h₁ := w316627 hX w598021 fun c => -(c.1.val : ℤ)
  have hY : w369767 (v156606 (v156606 X fun ω => -w136914 E ω) fun ω => -(p * w136914 E' ω)) ∧
      Indep (v156606 (v156606 X fun ω => -w136914 E ω) fun ω => -(p * w136914 E' ω)) (v908891 E E') :=
    w316627 h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := w115697 p hu hX w598021
  have p₂ := w043498 hX w598021 ⟨w063112.w812984 hu, w004449⟩ (w918754 E E')
  have w228972 := T.w907751 j hj.le
  have w173738 : w521195 (ρ • w999028 η lam • T.G j E') := ((w228972.w252960 E' w745764).smul _).smul ρ
  have fa : v050344 E' (ρ • w999028 η lam • T.G j E') := w979112 (w979112 (w228972.eqv.v062926 w745764) _) ρ
  refine (w735349 hy l ρ p p₁ p₂ w173738 fa).trans ?_
  have f₁ := w521720 l ρ hy p₁.1
  have f₂ := w521720 l ρ hy p₂.1
  rw [w916375, w916375, (w408906 p₁.2 w173738 fa f₁.1 f₁.2).2, (w408906 p₂.2 w173738 fa f₂.1 f₂.2).2,
    ← w658576, ← w658576,
    w661912 (w999028 η lam • T.G j E'), w661912 (w999028 η lam • T.G j E')]
  refine (w834225 _ _ _).trans ?_
  rw [w903466.v039638, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (v156606 (v156606 X fun ω => -w136914 E ω)
    fun ω => -(p * w136914 E' ω)) ⊞₂ w999028 η lam • T.G j E') _).trans
    (add_le_add ((w834225 _ _ _).trans ?_)
      (hP.two _ E' (w250976.2 ⟨h₁.1, w745764, h₁.2.mono (w656511 _) (w240671 E E')⟩)))) ρ.2
  convert w137476 hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [v156606]
  push_cast
  ring

end w357961.w080701.w181844
