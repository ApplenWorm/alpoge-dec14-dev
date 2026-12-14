import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w488572

def w070497 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a : PadicAlgCl p) (A B C : F → F) : Prop :=
  (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
  (∀ ρ, w668408 c a ρ → w710782 (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (w231743 c a → w710782 (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, w231743 c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1

def v989340 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (s : A.I × PadicAlgCl p) : (F → F) × (F → F) × (F → F) :=
  if h : ∃ T : (F → F) × (F → F) × (F → F), w070497 (A.H s.1).tov930451 s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)

def w942314 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (s : A.I × PadicAlgCl p) : F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (v989340 A s).1 (v989340 A s).2.1 (v989340 A s).2.2 ((A.H s.1).δ s.2)

theorem w103232 (hS : w514921) {p : ℕ} [Fact p.Prime] (hp : p = 2) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    (A : v420879 l D) (hA : A.w514595) (s : A.I × PadicAlgCl p) (hs : w231743 (A.c s.1) s.2 ∨ s.2 = 0) :
    w070497 (A.H s.1).tov930451 s.2 (v989340 A s).1 (v989340 A s).2.1 (v989340 A s).2.2 := by
  have hex : ∃ T : (F → F) × (F → F) × (F → F), w070497 (A.H s.1).tov930451 s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, w604799, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).tov930451 he w604799 hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold v989340
  rw [dif_pos hex]
  exact hex.choose_spec

theorem w472946 (r : ℝ) (s : ℤ) :
    w553964 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold w553964
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem w624887 (r : ℝ) (s : ℤ) :
    w875373 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold w875373
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem w294304 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem w349557 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem w437230 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    w553964 (γ * δ) = w553964 γ + w553964 δ ∧ w875373 (γ * δ) = w875373 γ + w875373 δ ∧ w553964 γ⁻¹ = -w553964 γ ∧ w875373 γ⁻¹ = -w875373 γ ∧
    (γ ≤ δ ↔ w553964 γ < w553964 δ ∨ (w553964 γ = w553964 δ ∧ w875373 δ ≤ w875373 γ)) ∧
    (w553964 γ = w553964 δ → w875373 γ = w875373 δ → γ = δ) ∧ w553964 1 = 0 ∧ w875373 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := w294304 γ hγ
  obtain ⟨b, n, rfl⟩ := w294304 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, w472946, w472946, w472946]
  · rw [hmul, w624887, w624887, w624887]
    ring
  · rw [hinv, w472946, w472946]
  · rw [hinv, w624887, w624887]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, w472946,
      w472946, w624887, w624887]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [w472946, w472946, w624887, w624887]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [w349557, w472946]
  · rw [w349557, w624887]
    simp

theorem w400804 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.w579066 x ≤ S.w579066 y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.w579066 x ≠ 0 := (S.w579066).ne_zero_iff.2 hx
    have hy0 : S.w579066 y ≠ 0 := (S.w579066).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have w590547 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := w437230 _ _ hxd w590547
    obtain ⟨-, -, -, -, w635673, w979414, -, -⟩ := w437230 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact w635673.2 (Or.inl h)
    · exact (w979414 h ((S.w342915 x).trans (S.w342915 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.w579066 (p : F) ≠ 0 := (S.w579066).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, w802905⟩ := w437230 1 (S.w579066 (p : F)) one_ne_zero h0
    have hlg : w553964 (S.w579066 (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, w802905, S.w342915]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, w860464, -⟩ := w437230 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', w860464, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem w594515 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    {base : Set F} {T : A.I × PadicAlgCl p → Set F} (N : v394223 A base T)
    (h : ∃ x, Nonempty (N.S x).Dir) (x : N.V) : Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩

theorem w190826 {p : ℕ} [Fact p.Prime] (hp : p = 2) (hF : v175688) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} (S : v895175 2 (PadicAlgCl p) F D)
    (d : S.Dir) {z : F} {c a : PadicAlgCl p} (H : v930451 D z c) (A B C : F → F) (hd : w070497 H a A B C)
    (hodd : Odd (w875373 (S.w d (z - algebraMap _ F a))))
    (w815496 : ∀ g h, (∀ ρ, w668408 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    w702175 (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2 : S.w d (2 : F) < 1 := by
    have hB := (w400804 S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨w815496 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, w815496 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    w815496 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩

theorem w119637 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem w003364 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  constructor <;> simp [w553964, w875373] <;> rfl

theorem w391697 {a : Γ} (h0 : w553964 a = 0) (h1 : 0 ≤ w875373 a) : a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (w119637 ha one_ne_zero).2
      (.inr ⟨by rw [h0, w003364.1], by rw [w003364.2]; exact h1⟩)

theorem w901818 {a : Γ} (ha : a ≠ 0) (h0 : w553964 a = 0) (h1 : w875373 a = 0) : a = 1 :=
  le_antisymm (w391697 h0 h1.ge)
    ((w119637 one_ne_zero ha).2 (.inr ⟨by rw [h0, w003364.1],
      by rw [w003364.2, h1]⟩))

theorem w758885 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  w901818 ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)

theorem w465810 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : w877358 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (w758885 hu hc).le


theorem w563430 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (hfl : v078632 D) (S : v895175 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : w070497 (A.H s.1).tov930451 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (base : Set F) (w559697 : A.w682111 base s (S.w d)) :
    w464291 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := w559697
  have w618899 : ∀ b ∈ P, w877358 (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => w465810 (w618899 b hb) c }
  have hR : ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have w899938 : ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).w012600 s.2 b x (hP b hb).1 (hx b hb)
  have h2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have w132534 : (2 : F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have w464548 : (2 : F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, w758885 (w618899 b hb) two_ne_zero, inv_one]
  have w733085 : A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he : A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b) + algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (w465810 (w618899 b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact w391697 (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [w901818 ((Valuation.ne_zero_iff _).2 h0) ((w618899 b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [map_inv₀,
        w901818 ((Valuation.ne_zero_iff _).2 h0) ((w618899 b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA : A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB : B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC : C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (w618899 b hb) g (hg b hb), w899938 g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) w733085) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ w464548) hC) (w899938 _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (w899938 _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem w132534 hA) (w899938 _ hA)
  · exact mul_mem (mul_mem (mul_mem w132534 w733085) hB) (w899938 _ hB)
  · exact mul_mem (pow_mem hB 2) (w899938 _ w733085)

theorem w375600 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, w553964 (u g) = 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : u g ≤ u h ↔ w875373 (u h) ≤ w875373 (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(w437230 (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp

theorem w030170 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, w553964 (u g) = 0)
    {g : F} (hg : g ≠ 0) : u g ≤ 1 ↔ 0 ≤ w875373 (u g) := by
  have h1 := w375600 u hu hg one_ne_zero
  rwa [map_one, (w437230 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1

theorem w542083 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : w875373 (γ ^ k) = k * w875373 γ := by
  induction k with
  | zero => simpa using (w437230 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (w437230 _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring

theorem w354966 {γ : Γ} (hγ : γ ≠ 0) (n : ℤ) : w875373 (γ ^ n) = n * w875373 γ := by
  cases n with
  | ofNat k => simpa using w542083 hγ k
  | negSucc k =>
    rw [zpow_negSucc, (w437230 _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, w542083 hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem w198508 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (hfl : v078632 D) (S : v895175 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : w070497 (A.H s.1).tov930451 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (w591434 : Set F) (w890221 : A.w222322 w591434 s (S.w d)) :
    w222322 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) w591434 d
      ((A.H s.1).u s.2) := by
  have w660186 : w231743 (A.c s.1) s.2 := w890221.1
  obtain ⟨w618899, hπ⟩ := (A.H s.1).place s.2 w660186
  have hlg : ∀ g, w553964 ((A.H s.1).u s.2 g) = 0 := w618899.1
  have w452736 : A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [w875373] at hπ
  have w713276 : ∀ x : F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have w237831 : (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (w030170 _ hlg w452736).2 (by rw [hπ]; norm_num)
  have h2 : (A.H s.1).u s.2 2 = 1 := by
    have h2K : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
    have w279899 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have w739633 : (2 : F) ≠ 0 := by
      rw [w279899]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := w437230 1 1 one_ne_zero one_ne_zero
    refine (w437230 _ _ (w713276 _ w739633) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, w279899]
      exact w618899.2 2
  unfold w222322
  refine ⟨w618899, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g w105040
    have hg : g ≠ 0 := by
      rintro rfl
      exact w105040 (map_zero D)
    have hreg : ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ w618899 x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (w030170 _ hlg w105040).1 (hreg g ((w030170 _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with w340954
      set n := w875373 (u g) with hn
      set e := g * π ^ (-n) with he
      have he0 : e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ w452736)
      have w026012 : u π ≠ 0 := w713276 _ w452736
      have w908484 : w875373 (u e) = 0 := by
        rw [he, map_mul, (w437230 _ _ (w713276 _ hg) (w713276 _ (zpow_ne_zero _ w452736))).2.1, map_zpow₀,
          w354966 w026012, hπ, ← hn]
        ring
      have he1 : u e ≤ 1 := (w030170 _ hlg he0).2 w908484.ge
      have w112245 : g = e * π ^ n := by
        rw [he, mul_assoc, ← zpow_add₀ w452736, neg_add_cancel, zpow_zero, mul_one]
      have w678409 : D g = D e * π ^ n + e * ((n : F) * (π ^ (n - 1) * D π)) := by
        conv_lhs => rw [w112245]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1 : u (n : F) ≤ 1 := by
        by_cases w143865 : (n : F) = 0
        · rw [w143865, map_zero]
          exact zero_le
        · refine (w030170 _ hlg w143865).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (w618899.2 _).ge
      have w372603 : u (D π) ≤ 1 := hreg π w237831
      have hpn : π ^ n = π ^ (n - 1) * π := by
        rw [← zpow_add_one₀ w452736, sub_add_cancel]
      have hb : u (D g) ≤ u (π ^ (n - 1)) := by
        rw [w678409]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π ^ (n - 1))]
          calc u (D e) * (u (π ^ (n - 1)) * u π) ≤ u (π ^ (n - 1)) * u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' w237831
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n : F), Valuation.map_mul u (π ^ (n - 1))]
          calc u e * (u (n : F) * (u (π ^ (n - 1)) * u (D π)))
              ≤ u (n : F) * (u (π ^ (n - 1)) * u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π ^ (n - 1)) * u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' w372603
      have w088828 := (w375600 _ hlg w105040 (zpow_ne_zero _ w452736)).1 hb
      rw [map_zpow₀, w354966 w026012, hπ] at w088828
      linarith
  · intro g
    rw [hδ]
    have hc : ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x w660186).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 w660186
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with w340954
    set δ := (A.H s.1).δ s.2 with w930953
    have ha : u (A' g) ^ 2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb : u π * u (B' g) ^ 2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc : u (C' g) ≤ u g := (hP g).2.2
    have t1 : u (2 * A' g * δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g) * u (δ (A' g)) ≤ u (A' g) * u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g) ^ 2 := (sq _).symm
        _ ≤ u g := ha
    have t2 : u (2 * π * B' g * δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π * u (B' g) * u (δ (B' g)) ≤ u π * u (B' g) * u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have w823203 : u (B' g ^ 2 * δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g) ^ 2 * u (δ π) ≤ u (B' g) ^ 2 * u π := mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := mul_comm _ _
        _ ≤ u g := hb
    have hX : u ((δ g - 2 * A' g * δ (A' g) - 2 * π * B' g * δ (B' g) - B' g ^ 2 * δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) w823203
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(w890221.2 g hg).1, (w890221.2 g hg).2.1⟩

theorem w646667 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (hfl : v078632 D) (S : v895175 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : w070497 (A.H s.1).tov930451 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (w591434 : Set F) (w890221 : A.w222322 w591434 s (S.w d)) :
    w910758 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) w591434 d :=
  ⟨_, w198508 A hfl S d s A' B' C' hd hδ w591434 w890221⟩

theorem w620674 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.w579066 x = S.w579066 y :=
  le_antisymm ((w400804 S d).1 x y h.le) ((w400804 S d).1 y x h.ge)

theorem w803396 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : v895175 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : v930451 D z c) (A B C : F → F) (hd : w070497 H a A B C)
    (hodd : Odd (w875373 (S.w d (z - algebraMap _ F a))))
    (w815496 : ∀ g h, (∀ ρ, w668408 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    w476491 S.w579066 (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (w400804 S d).1
  have w389500 : w875373 (0 : Γ) = 0 := by simp [w875373]
  have w846707 : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, w389500] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 w846707
  refine ⟨w846707, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have w713276 : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg w875373 heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (w437230 _ _ hwx hwx).2.1, (w437230 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (w437230 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) w713276
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact w620674 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact w620674 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact w815496 _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2

theorem w071003 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : v930451 D z c)
    (w : Valuation F Γ) (w815496 : ∀ g h, (∀ ρ, w668408 c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply w815496
  intro ρ hρ
  have w401770 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.w290733 a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have w573381 : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have w713276 : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact w401770
    rw [div_eq_one_iff_eq w713276] at hg
    exact hg
  have hl := H.w994276 a ρ hρ g
  rw [map_mul, map_mul, w573381]
  rw [map_mul] at hl
  exact hl

theorem w586647 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w198150 S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.w579066 (D (τ d)) * S.w579066 t = S.w579066 (τ d) * S.w579066 (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (w400804 S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.w579066 (τ d)), mul_comm (S.w579066 (D (τ d)))]
  exact h2

theorem w690685 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w198150 S t) (w378312 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      w875373 (S.w d g) + w875373 (S.w d (D (τ d))) ≤ w875373 (S.w d (D g)) + w875373 (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact w378312 (map_zero D)
  have w105040 : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 w378312))
      heq.symm
  refine ⟨w105040, ?_⟩
  obtain ⟨w551961, w110744⟩ := hτ d
  have hrel := w586647 S t hB τ hlip d
  have hw0 : S.w579066 (D g * τ d) = S.w579066 (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.w579066 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.w579066 (D g) * S.w579066 (τ d) * S.w579066 t = (S.w579066 (D g) * S.w579066 t) * S.w579066 (τ d) := by ac_rfl
      _ = S.w579066 g * (S.w579066 (τ d) * S.w579066 (D t)) := by rw [heq]; ac_rfl
      _ = S.w579066 g * S.w579066 (D (τ d)) * S.w579066 t := by rw [← hrel]; ac_rfl
  have hlg : w553964 (S.w d (D g * τ d)) = w553964 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero w105040 w551961)
  have w570428 : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg w110744)
  rcases ((w437230 _ _ n1 w570428).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (w437230 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 w110744)).2.1,
      (w437230 _ _ ((Valuation.ne_zero_iff _).2 w105040) ((Valuation.ne_zero_iff _).2 w551961)).2.1]
      at h
    linarith

theorem w882480 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w198150 S t) (w378312 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, w875373 (S.w d (τ d)) - w875373 (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t)) (d : S.Dir)
    (hz : w875373 (S.w d g) = 0) : 0 ≤ w875373 (S.w d (D g)) := by
  have w105040 := (w690685 S t hB w378312 τ hτ hlip g hg heq d).1
  have w371075 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact w371075 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := w437230 (1 : Γ) 1 one_ne_zero one_ne_zero
  have w216540 : w553964 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have w068834 : w875373 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have w678409 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have w973017 : S.w579066 (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have w264712 : w875373 (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have w701715 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have w655779 : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have w713276 : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (w437230 _ _ w713276 one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, w973017, w216540]
    · rw [map_mul, (w437230 _ _ w701715 ((Valuation.ne_zero_iff _).2 hg)).2.1, w264712, hz,
        w068834, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq w655779)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have w706330 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, w678409]
  have w767044 : h ≠ 0 := by
    intro h0
    have := w706330
    rw [h0, map_zero] at this
    exact mul_ne_zero hci w105040 this.symm
  have w424826 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 w767044
  have w103909 : w553964 (S.w d h) ≤ 0 := by
    rcases ((w437230 _ _ w424826 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have w095200 : S.w579066 h ≤ 1 := by
    refine ((w437230 _ _ ((Valuation.ne_zero_iff _).2 w767044) one_ne_zero).2.2.2.2.1).2 ?_
    rw [w216540, w068834, S.w342915, ← S.size d]
    rcases lt_or_eq_of_le w103909 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have w478220 : S.w579066 (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 w378312
  have w555426 : S.w579066 (D h * t) = S.w579066 (D t) := by
    rw [w706330, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, w973017, one_mul]
  have w700477 : S.w579066 (D h * t) ≤ S.w579066 h * S.w579066 (D t) := hB.2 h
  have w320434 : S.w579066 h * S.w579066 (D t) ≤ S.w579066 (D t) := mul_le_of_le_one_left' w095200
  have w164859 : S.w579066 (D h * t) = S.w579066 h * S.w579066 (D t) :=
    le_antisymm w700477 (by rw [w555426]; exact w320434)
  have w012041 : S.w579066 h = 1 := by
    apply mul_right_cancel₀ w478220
    rw [one_mul, ← w164859, w555426]
  have w999978 : 1 ≤ w875373 (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((w437230 _ _ one_ne_zero w424826).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [w216540, S.size, w012041, w216540]
    · rw [w068834]; omega
  obtain ⟨-, hk⟩ := w690685 S t hB w378312 τ hτ hlip h w767044 w164859 d
  have w340921 : w875373 (S.w d (D h)) = w875373 (S.w d (D g)) := by
    rw [w706330, map_mul, (w437230 _ _ w701715 ((Valuation.ne_zero_iff _).2 w105040)).2.1, w264712,
      zero_add]
  have := h1 d
  linarith

theorem w227053 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w198150 S t) (w378312 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, w875373 (S.w d (τ d)) - w875373 (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, w875373 (S.w d (τ d)) - w875373 (S.w d (D (τ d))) ≤ 0) : w505239 S X := by
  refine ⟨t, hB, w378312, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := w690685 S t hB w378312 τ hτ hlip g hg heq d
  have ha : w875373 (S.w d g) - 1 ≤ w875373 (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun w537520 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le w537520 with hpos | w579418
    · linarith
    · exact w882480 S t hB w378312 τ hτ hlip h1 g hg heq d w579418.symm
  · have := h0 d hX
    linarith

theorem w076476 (γ : Γ) (hγ : γ ≠ 0) (hl : w553964 γ = 0) : w875373 γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [w553964] using hl
  have ho : w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [w875373]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy : ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have : Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl

theorem w687121 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (w573381 : w877358 K v) (g : F) (hg : g ≠ 0) : w875373 (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have w713276 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [w076476 (v g) w713276 (w573381.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr w713276)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem w924949 {F : Type} [Field F] (v : Valuation F Γ) (g : F) (hg : g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have w713276 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr w713276), not_le]

theorem w282416 {K F : Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (w573381 : w877358 K v) (hv' : w877358 K v') (h : ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g : F) :
    (w875373 (v g) ≠ 0 ↔ w875373 (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg : g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, w687121 v w573381 g hg, w687121 v' hv' g hg, h g, h g⁻¹]
  · rw [w924949 v g hg, w924949 v' g hg, h g⁻¹]

theorem w300043 (p : ℕ) [hp : Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ := by
  have h : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ = ‖((n : ℕ) : ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2 : p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le

theorem w760144 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D) (s : A.I × PadicAlgCl p)
    {w : Valuation F Γ} (w815496 : A.v977017 s w) (x c : PadicAlgCl p) (hc : c ≠ 0)
    (hx : ‖x‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2 : ℕ) : F) * w (algebraMap _ F c) := by
  have h2 : ((2 : ℕ) : F) = algebraMap _ F ((2 : ℕ) : PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply w815496.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have w713276 : ((2 : ℕ) : PadicAlgCl p) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1 : V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3 : V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 w713276
  have hlg : w553964 (V (algebraMap _ F x)) ≤
      w553964 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have w088828 : w875373 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) ≤
      w875373 (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(w437230 _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, w088828⟩

theorem w233843 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (S : v895175 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (hδ : S.δ d = (A.H s.1).δ s.2) (w815496 : A.v977017 s (S.w d)) (w591434 : Set F)
    (w890221 : A.w222322 w591434 s (S.w d)) (v : Valuation F Γ) (w573381 : w877358 (PadicAlgCl p) v)
    (w789555 : ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    w494574 2 (PadicAlgCl p) w591434 (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with w428303
  have hu : w877358 (PadicAlgCl p) u := ((A.H s.1).place s.2 w890221.1).1
  have w513829 := w282416 v u w573381 hu w789555
  refine ⟨fun g hg => ⟨fun h => (w789555 g).2 ((w890221.2 g hg).2.1 h), fun c hc h =>
    (w890221.2 g hg).2.2 c hc ((w513829 (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', w038255, w342257⟩ := ((A.H s.1).centre s.2 g w890221.1).2 c hc ((w513829 _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (w513829 _).2.2 w038255
  · rw [hδ, (A.H s.1).w220534, ← map_sub]
    exact w760144 A s w815496 (t' - c * l c) c hc
      (w342257.trans (mul_le_mul_of_nonneg_right (w300043 p) (norm_nonneg _)))

theorem w181567 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (hA : A.w514595) (hfl : v078632 D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)

end w488572

theorem w488572 : w498333 := by
  intro hN hS hF p _ F _ _ D hp l A w365556 hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have w333658 : D (A.z (A.w156992 ⟨A.root, t0 true⟩).1) ≠ 0 := w488572.w181567 A w365556 hfl _
  let base' : Set F := insert (A.z (A.w156992 ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub : ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (w488572.w942314 A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir : ∀ x, Nonempty (N.S x).Dir := by
    apply w488572.w594515 A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using w333658)
    exact ⟨x, ⟨d⟩⟩
  have w815496 : ∀ x (d : (N.S x).Dir), A.v977017 (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.w617739 ⟨x, d⟩).1
  have hδ : ∀ x (d : (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.w617739 ⟨x, d⟩).2.1
  have w554030 : ∀ x (d : (N.S x).Dir),
      w488572.w070497 (A.H (N.src ⟨x, d⟩).1).tov930451 (N.src ⟨x, d⟩).2
      (w488572.v989340 A (N.src ⟨x, d⟩)).1 (w488572.v989340 A (N.src ⟨x, d⟩)).2.1
      (w488572.v989340 A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => w488572.w103232 hS rfl A w365556 _ (w815496 x d).1
  have hq : ∀ x (d : (N.S x).Dir), w488572.w942314 A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (w488572.v989340 A (N.src ⟨x, d⟩)).1 (w488572.v989340 A (N.src ⟨x, d⟩)).2.1
        (w488572.v989340 A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key : ∀ x (d : (N.S x).Dir),
      T ((N.S x).δ d) (w488572.w942314 A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz : ∀ x (d : (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have w713276 : ∀ x (d : (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (w815496 x d).2.1
    rw [h, map_zero] at this
    simp [w875373] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => w488572.w942314 A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    w336717 := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    w928708 := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact w488572.w190826 rfl hF (N.S x) d (A.H _).tov930451 _ _ _ (w554030 x d)
      (w815496 x d).2.1 (w815496 x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := w488572.w563430 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (w554030 x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (w488572.w646667 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (w554030 x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine w488572.w227053 (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact w488572.w803396 (N.S x) d0 (A.H _).tov930451 _ _ _ (w554030 x d0) (w815496 x d0).2.1
        (w815496 x d0).2.2
    · intro g
      rw [← map_mul]
      exact (w488572.w400804 (N.S x) d0).1 _ _
        (w488572.w071003 (A.H _).tov930451 _ (w815496 x d0).2.2 g)
    · rw [hDz]
      exact w488572.w181567 A w365556 hfl _
    · intro d
      refine ⟨w713276 x d, ?_⟩
      rw [hDz]
      exact w488572.w181567 A w365556 hfl _
    · intro d g
      exact w488572.w071003 (A.H _).tov930451 _ (w815496 x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.w617739 ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc : N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.w476332 x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v w573381 ⟨g, hg, w088828⟩
    obtain ⟨i, a, w660186, w789555⟩ := A.all v w573381 ⟨g, w088828⟩
    have w278936 : w875373 ((A.H i).u a g) ≠ 0 :=
      (w488572.w282416 v _ w573381 ((A.H i).place a w660186).1 w789555 g).1.1 w088828
    obtain ⟨⟨x, d⟩, w671154, w890221⟩ := N.marks i a w660186 ⟨g, hsub g hg, w278936⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← w671154] at w890221
    have w297365 : ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [w671154]
      exact w789555
    exact w488572.w233843 A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (w815496 x d) _ w890221 v w573381
      w297365
  · refine ⟨fun c => c * l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).w220534]
  · rintro v w573381 ⟨g, hg, w088828⟩
    obtain ⟨i, a, w660186, w789555⟩ := A.all v w573381 ⟨g, w088828⟩
    have w278936 : w875373 ((A.H i).u a g) ≠ 0 :=
      (w488572.w282416 v _ w573381 ((A.H i).place a w660186).1 w789555 g).1.1 w088828
    obtain ⟨⟨x, d⟩, w671154, w890221⟩ := N.marks i a w660186 ⟨g, hsub g hg, w278936⟩
    refine ⟨x, d, (A.H i).u a, w789555, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← w671154] at w890221
    have hu : (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [w671154]
    rw [hu]
    exact w488572.w198508 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (w554030 x d)
      (hδ x d) _ w890221

end w439130.w165290
