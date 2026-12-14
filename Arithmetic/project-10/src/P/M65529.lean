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

variable {yo} (hy : Eqv yo) {X : w131897 → ZMod q} {E : w131897 → ZMod P}
theorem w121644 (hu : w369767 (v908891 X E)) : w369767 (v156606 X fun ω => -w136914 E ω) :=
  let ⟨hX, _, hi⟩ := w250976.1 hu
  (w447101 hX hi (by w539688)).1
include hy
theorem w640057 (hu : w369767 (v908891 X E)) (g : w328301) : g • w916375 l ρ yo X E = w916375 l ρ yo (w205776 g X) (w205776 g E) := by
  rw [w916375, w497732, smul_comm, hy g _ (w121644 hu), smul_comm, w700113 g (w250976.1 hu).1.1]
  rfl
theorem w590803 (hu : w369767 (v908891 X E)) : v050344 (v908891 X E) (w916375 l ρ yo X E) :=
  w005887 (w630077 hy (w121644 hu) (by w539688) ρ) (w630077 w401404 (w250976.1 hu).1 (w918754 _ _) l)
theorem w306526 (hu : w369767 (v908891 X E)) : w654339 l ρ yo E = w831599 E (w916375 l ρ yo X E) := by
  have ex : ∃ X : w131897 → ZMod q, w369767 (v908891 X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (w664926 ex.choose_spec hu)
  have w315688 : w205776 g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have w269027 : w205776 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [w654339, dite_eq_left ex, ← w348128 E _ g w269027, w622988, w640057 l ρ hy ex.choose_spec, w315688, w269027]
theorem w624666 : Eqv (w654339 l ρ yo : (w131897 → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := w264918 (ZMod q) hE.1
  have hu := w291054 hX hE hi
  rw [w306526 l ρ hy hu, w622988, w640057 l ρ hy hu, w306526 l ρ hy (X := w205776 g X) (E := w205776 g E) (hu.w205776 g)]
theorem w928251 [W.IsDense] {Γ : Type} {Z : w131897 → Γ} (hu : w369767 (v908891 X E)) (hi : Indep Z (v908891 X E)) {a : W.M.F}
    (hN : w521195 a) (ha : v050344 Z a) : a ⊞₂ w654339 l ρ yo E = w831599 (v908891 Z E) (a ⊞₂ w916375 l ρ yo X E) := by
  rw [w680648 hi (w240671 _ _) hN ha (w590803 l ρ hy hu), w306526 l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : v298554 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (w131897 → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : w286200 T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem w990562 {Δ : Type} {X : w131897 → ZMod q} {A : w131897 → Δ} {V : w131897 → ℤ} {E : w131897 → ZMod (p ^ n)} (hX : w369767 X)
    (hi : Indep X A) (hV : w704569 V A) (hE : w704569 E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (v156606 X fun ω => V ω - w136914 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (w667195 hi fun ω ω' e => by simp only [w136914, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, w009770, sub_self]
  · have h₁ := w675263 E ω
    have h₂ : (w136914 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast w413338 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem w058920 : w838105 (ρ * δ) (w654339 l ρ yo : (w131897 → ZMod (p ^ n)) → W.M.F) fun E => l • w851296 W E := fun E E₀ hu => by
  obtain ⟨w087680, w472889, w680519⟩ := w250976.1 hu
  obtain ⟨X, w275999, iX⟩ := w264918 (ZMod q) hu.1
  obtain ⟨w554119, w512198⟩ := w447101 (V := w136914 E₀) w275999 iX (by w539688)
  obtain ⟨w143549, w833858⟩ := shift w087680 w680519 (w656511 E₀)
  obtain ⟨w406260, w990987⟩ := w447101 (V := fun ω => -w136914 E ω) w275999 iX (by w539688)
  set E' := fun ω => E ω + E₀ ω with w745764
  have i₀ : Indep E₀ (v908891 X E) := w257808 iX w680519
  have w722138 : Indep (v156606 X (w136914 E₀)) (v908891 E' E₀) := w667195 w512198 (by rw [w745764]; w539688)
  have i₁ : Indep E₀ (v908891 (v156606 X (w136914 E₀)) E') := w257808 w722138 w833858
  have p₀ := w291054 w275999 w087680 (w667195 iX (w918754 _ _))
  have p₁ := w291054 w554119 w143549 (w667195 w722138 (w918754 _ _))
  have w824006 := (w386961 (W := W) w472889.1).smul l
  have w461042 : v050344 E₀ (l • w851296 W E₀) := w979112 (w866599 w472889.1) l
  have part : w704569 (v908891 E₀ E') (v908891 E₀ E) ∧ w704569 (v908891 E₀ E) (v908891 E₀ E') := by
    refine ⟨by rw [w745764]; w539688, fun ω ω' e => ?_⟩
    simp only [v908891, Prod.mk.injEq, w745764] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [w661912 _ (l • w851296 W E₀), w661912 _ (l • w851296 W E₀), w928251 l ρ hy p₁ i₁ w824006 w461042, w928251 l ρ hy p₀ i₀ w824006 w461042,
    w542026 part.1 part.2]
  refine (w207485 _ _ _).trans ?_
  have merge : ∀ {Y : w131897 → ZMod q} {L : w131897 → ZMod (p ^ n)}, w369767 (v908891 Y L) → Indep E₀ (v908891 Y L) →
      l • w851296 W E₀ ⊞₂ w916375 l ρ yo Y L = ρ • yo (v156606 Y fun ω => -w136914 L ω) ⊞₂ l • w851296 W (v908891 E₀ Y) := fun {Y L} hY hi => by
    rw [w916375, w867783 hi w824006 w461042 (w630077 hy (w121644 hY) (by w539688) ρ)
      (w630077 w401404 (w250976.1 hY).1 (w918754 _ _) l), (w878789 (w667195 hi (w918754 _ _))).1,
      w658576]
  have w118672 : w851296 W (v908891 E₀ (v156606 X (w136914 E₀))) = w851296 W (v908891 E₀ X) := by
    refine w715882 (by w539688) fun ω ω' e => ?_
    simp only [v908891, Prod.mk.injEq, v156606, w136914] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, w118672]
  refine (w834225 _ _ _).trans ?_
  rw [w903466.v039638]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := w990562 hj hP hm (V := fun ω => w136914 E ω + w136914 E₀ ω) (E := E') w406260 w990987 (by w539688) (by rw [w745764]; w539688)
    (fun ω => by simp [w009770, w745764]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (w136914 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast w413338 E ω
      have h₂ : (w136914 E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast w413338 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [w675263 E ω, w675263 E₀ ω]
  convert carry using 3
  funext ω
  simp only [v156606]
  push_cast
  ring

theorem w728403 {E E' : w131897 → ZMod (p ^ n)} (hu : w369767 (v908891 E E')) :
    dist (ρ • w999028 η lam • T.G j E' ⊞₂ w654339 l ρ yo (v642264 E E' p)) (ρ • w999028 η lam • T.G j E' ⊞₂ w654339 l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨w087680, w143549, w680519⟩ := w250976.1 hu
  obtain ⟨X, w275999, iX⟩ := w264918 (ZMod q) hu.1
  have fL : w704569 (v642264 E E' p) (v908891 E E') := by unfold v642264; w539688
  obtain ⟨w977210, iL⟩ : w369767 (v642264 E E' p) ∧ Indep (v642264 E E' p) E' := shift w087680 w680519 (by w539688)
  have i₀ : Indep E' (v908891 X E) := w257808 iX w680519
  have i₁ : Indep E' (v908891 X (v642264 E E' p)) := w257808 (w667195 iX (w810160 fL (w240671 _ _))) iL
  have p₀ := w291054 w275999 w087680 (w667195 iX (w918754 _ _))
  have p₁ := w291054 w275999 w977210 (w667195 iX fL)
  have w228972 := T.w907751 j hj.le
  have w043592 := ((w228972.w252960 _ w143549).smul (w999028 η lam)).smul ρ
  have w605166 : v050344 E' (ρ • w999028 η lam • T.G j E') := w979112 (w630077 w228972.eqv w143549 (w656511 _) _) ρ
  have part : w704569 (v908891 E' E) (v908891 E' (v642264 E E' p)) := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq, v642264] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [w928251 l ρ hy p₁ i₁ w043592 w605166, w928251 l ρ hy p₀ i₀ w043592 w605166,
    w542026 (Z := v908891 E' (v642264 E E' p)) (Z' := v908891 E' E) (by unfold v642264; w539688) part]
  refine (w207485 _ _ _).trans ?_
  have merge : ∀ {L : w131897 → ZMod (p ^ n)}, w369767 (v908891 X L) → Indep E' (v908891 X L) →
      ρ • w999028 η lam • T.G j E' ⊞₂ w916375 l ρ yo X L =
        ρ • (yo (v156606 X fun ω => -w136914 L ω) ⊞₂ w999028 η lam • T.G j E') ⊞₂ l • w851296 W X := fun {L} hL hi => by
    rw [w916375, (w408906 hi w043592 w605166 (w630077 hy (w121644 hL) (by w539688) ρ)
      (w630077 w401404 w275999 (w918754 _ _) l)).2, w658576, w661912 (ρ • w999028 η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (w834225 _ _ _).trans ?_
  rw [w903466.v039638, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨w406260, w990987⟩ := w447101 (V := fun ω => -w136914 E ω) w275999 iX (by w539688)
  obtain ⟨w188269, i₂⟩ := w447101 (V := fun ω => -(p * w136914 E' ω)) w406260 w990987 (by w539688)
  have two := hP.two _ E' (w291054 w406260 w143549 (w667195 w990987 (w240671 _ _)))
  have carry := w990562 hj hP hm (V := fun ω => w136914 E ω + p * w136914 E' ω) (E := v642264 E E' p) w188269 i₂ (by w539688) fL
    (fun ω => by simp [w009770, v642264]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (w136914 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast w413338 E ω
      have h₂ : (p : ℝ) * (w136914 E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast w413338 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (w136914 E' ω : ℝ) := mul_nonneg (by positivity) (w675263 E' ω)
      push_cast
      constructor <;> linarith [w675263 E ω]
  rw [show (v156606 (v156606 (v156606 X fun ω => -w136914 E ω) fun ω => -(p * w136914 E' ω)) fun ω => w136914 E ω + p * w136914 E' ω - w136914 (v642264 E E' p) ω) =
    v156606 X fun ω => -w136914 (v642264 E E' p) ω from funext fun ω => by simp only [v156606]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((w834225 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end w357961.w080701.w181844
