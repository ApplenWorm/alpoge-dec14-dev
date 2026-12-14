module

public import P.M82282
import P.M07929
import P.M11882

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803.w885143
open w903466

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem w766951 (hY : v631890.w937865 r Y) (w512847 : v631890.w937865 r Z)
    (h0 : Y (-r) = Z (-r)) (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (v631890.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  let P : L → Prop := fun a => a = ⊥ ∨ ∃ j, a = Y j ∨ a = Z j
  have cmp : ∀ a b, P a → P b → a ≤ b ∨ b ≤ a := by
    rintro a b (rfl | ⟨i, rfl | rfl⟩) (rfl | ⟨j, rfl | rfl⟩)
    all_goals first
      | exact Or.inl bot_le | exact Or.inr bot_le | exact hc i j | exact (hc j i).symm
      | exact ((le_total i j).imp (hY.anti ·) (hY.anti ·)).symm
      | exact ((le_total i j).imp (w512847.anti ·) (w512847.anti ·)).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * r ≤ 2 ^ q := ⟨2 * r, Nat.lt_two_pow_self.le⟩
  have key (χ : L → ℝ) (h₀ : χ ⊥ = 0) := v631890.w595259 hY w512847 hq h0 P
    (fun j => ⟨.inr ⟨j, .inl rfl⟩, .inr ⟨j, .inr rfl⟩⟩)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (sup_eq_right.2 h).symm ▸ hb)
      fun h => (sup_eq_left.2 h).symm ▸ ha)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (inf_eq_left.2 h).symm ▸ ha)
      fun h => (inf_eq_right.2 h).symm ▸ hb)
    χ h₀ 0 fun a b ha hb => by
      rcases cmp a b ha hb with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]; linarith
  have h₁ := key (-χ ·) (by simp [h₀])
  simp only [mul_zero, sub_zero, ← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] at h₁
  exact le_antisymm h₁ (by simpa using key χ h₀)

end Order

section w199009
variable {K : Type} [Field K] {M : w322504.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem w258992 (f : ℤ → ℝ) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ∑ i ∈ Finset.Ioc a b, f i + ∑ i ∈ Finset.Ioc b c, f i = ∑ i ∈ Finset.Ioc a c, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => by
    simp only [Finset.mem_Ioc] at hi hi'; omega)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private theorem w765906 (h : w904492.w327685 y ρ) {i : ℤ} (hi : i ≤ -(ρ : ℤ)) : y.step i = ⊤ := by
  have le := y.anti (show (i : ℝ) ≤ -(ρ : ℝ) by exact_mod_cast hi)
  rw [h.2.1] at le
  exact top_unique le

private theorem w456264 (h : w904492.w327685 y ρ) {i : ℤ} (hi : (ρ : ℤ) < i) : y.step i = ⊥ := by
  have le := y.anti (show (ρ : ℝ) + 1 ≤ i by exact_mod_cast Int.add_one_le_iff.2 hi)
  rw [h.2.2] at le
  exact le_bot_iff.1 le

private theorem w789285 (h : w904492.w327685 y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  have e1 := w258992 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ -(ρ : ℤ) by omega) (show -(ρ : ℤ) ≤ ρ by omega)
  have e2 := w258992 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ ρ by omega) (show (ρ : ℤ) ≤ (ρ + k : ℕ) by omega)
  have t1 : ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (-(ρ : ℤ)), φ (y.step i) = k * φ ⊤ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [w765906 h (Finset.mem_Ioc.1 hi).2],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (-(ρ : ℤ) - -((ρ + k : ℕ) : ℤ)).toNat = k by omega]
  have t2 : ∑ i ∈ Finset.Ioc (ρ : ℤ) (ρ + k : ℕ), φ (y.step i) = k * φ ⊥ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [w456264 h (Finset.mem_Ioc.1 hi).1],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (((ρ + k : ℕ) : ℤ) - ρ).toNat = k by omega]
  linarith

private theorem w688674 (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ') (c : ℝ) :
    (y ⊞₂ y').step c =
      v631890.conv (ρ + ρ') (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) ⌈c⌉ := by
  have hy : w510657 y 1 ((ρ + ρ' : ℕ) : ℝ) := w438137.2 (h.v558824 (Nat.le_add_right ρ ρ'))
  have hy' : w510657 y' 1 ((ρ + ρ' : ℕ) : ℝ) := w438137.2 (h'.v558824 (Nat.le_add_left ρ' ρ))
  rw [w510657.w074669 one_pos hy hy' c]
  simp only [div_one, mul_one, Nat.floor_natCast]

private theorem w585592 (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ') :
    w904492.w327685 (y ⊞₂ y') (ρ + ρ') := by
  refine ⟨fun a => by rw [w688674 h h', w688674 h h', Int.ceil_intCast], ?_, ?_⟩
  · have le := w560912.w486757 y y' (-(ρ : ℝ)) (-(ρ' : ℝ))
    rw [h.2.1, h'.2.1, top_inf_eq,
      show -(ρ : ℝ) + -(ρ' : ℝ) = -((ρ + ρ' : ℕ) : ℝ) by push_cast; ring] at le
    exact top_unique le
  · rw [w688674 h h', show ((ρ + ρ' : ℕ) : ℝ) + 1 = ((ρ + ρ' + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    refine le_bot_iff.1 (Finset.sup_le fun j _ => ?_)
    dsimp only
    rcases le_or_gt j ρ with hj | hj
    · rw [w456264 h' (show (ρ' : ℤ) < ρ + ρ' + 1 - j by omega)]; exact inf_le_right
    · rw [w456264 h hj]; exact inf_le_left

theorem w628945 (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ') (hc : w496816 y y')
    (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) +
        ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ + ρ' := ⟨_, rfl⟩
  rw [← hr]
  have hb : w904492.w327685 (y ⊞₂ y') r := hr ▸ w585592 h h'
  have hconv : ∀ x : ℤ,
      v631890.conv r (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) x = (y ⊞₂ y').step x :=
    fun x => by rw [hr, w688674 h h', Int.ceil_intCast]
  have hy := (w510657.w616492 one_pos (w438137.2 (h.v558824 (Nat.le_add_right ρ ρ'))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  have hy' := (w510657.w616492 one_pos (w438137.2 (h'.v558824 (Nat.le_add_left ρ' ρ))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  simp only [mul_one] at hy hy'
  have h0 : y.step ((-(r : ℤ) : ℤ) : ℝ) = y'.step ((-(r : ℤ) : ℤ) : ℝ) := by
    rw [w765906 (h.v558824 (hr ▸ Nat.le_add_right ρ ρ')) le_rfl,
      w765906 (h'.v558824 (hr ▸ Nat.le_add_left ρ' ρ)) le_rfl]
  have main := w766951 hy hy' h0 (fun i j => hc i j) (fun S => φ S - φ ⊥) (sub_self _)
  simp only [hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Int.card_Ioc, nsmul_eq_mul] at main
  have a1 := w789285 hb φ r
  have a2 := w789285 h φ ρ'
  have a3 := w789285 h' φ ρ
  rw [← hr] at a2
  rw [show ρ' + ρ = r by omega] at a3
  have hrR : (r : ℝ) = ρ + ρ' := by rw [hr]; push_cast; ring
  rw [show -((r + r : ℕ) : ℤ) = -(2 * r : ℤ) by push_cast; ring,
    show ((r + r : ℕ) : ℤ) = 2 * r by push_cast; ring] at a1
  rw [show (2 * (r : ℤ) - -(2 * r)).toNat = 4 * r by omega,
    show ((r : ℤ) - -r).toNat = 2 * r by omega] at main
  push_cast at main
  linear_combination -a1 + main + a2 + a3 - (φ ⊤ + φ ⊥) * hrR

theorem w211319 (U : M.Sub Unit) : w904492.w327685 (w560912.v777704 U : M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by norm_num),
    w560912.w768250 U (by norm_num)⟩
  have h0 : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  have h1 : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.ceil_le]
  simp only [w560912.w340612, h0, h1]

end w199009

section w175802
variable {L : Type*} [w694147 L] {y y' w w' : w560912 L}

def w840016 (w y : w560912 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem w840016.w957266 (h : w840016 w y) (h' : w840016 w' y') (hc : w496816 y y') : w496816 w w' := by
  intro a b
  rcases h a with ha | ha | ⟨c, hca⟩
  · exact Or.inr (by rw [ha]; exact le_top)
  · exact Or.inl (by rw [ha]; exact bot_le)
  rcases h' b with hb | hb | ⟨e, w758808⟩
  · exact Or.inl (by rw [hb]; exact le_top)
  · exact Or.inr (by rw [hb]; exact bot_le)
  · rw [hca, w758808]; exact hc c e

theorem w840016.v933416 (h : w840016 w y) (c : ℝ) : w840016 (w.v933416 c) y := fun a => by
  rw [w560912.w328518]; exact h (a - c)

theorem w382539 (y : w560912 L) (a : ℝ≥0) : w840016 (y.v311397 a) y := fun b => by
  rw [w560912.w664324]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem w508920 (y : w560912 L) (t : ℝ≥0) : w840016 (t • y) y := fun b => by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.zero_smul', w560912.w767154]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b / t, w560912.w927538 ht y b⟩)

theorem w838355 {U U' : L} (h : U' ≤ U) : w496816 (w560912.v777704 U) (w560912.v777704 U') := by
  intro a b
  simp only [w560912.w340612]
  split_ifs <;> simp [h]

end w175802

section w075803
variable {A : v746865} (d : v622112 A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem w135169 (h : w904492.w327685 y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  rw [v622112.D,
    (w438137.2 h).w266065 one_pos d.deg d.w978364 d.w379882 (r := ρ) (by simp)]
  simp

theorem w417725 (w971534 : A.w152852 y) (w197121 : A.w152852 y') (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ')
    (hc : w496816 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [w135169 d (w585592 h h'), w135169 d h, w135169 d h', w628945 h h' hc d.deg]
  ring

theorem w820902 (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ') (hc : w496816 y y') (z : A.M.F) (r : ℕ)
    (t : ℚ) :
    d.w731718 (y ⊞₂ y') z (ρ + ρ') r t = d.w731718 y z ρ r t + d.w731718 y' z ρ' r t := by
  simp only [v622112.w731718]
  exact w628945 h h' hc fun S =>
    d.w592511 (v746865.w258429 z r) (w872344 t r) S - w322504.w553964 S * (z.v463997 * Real.log |(t : ℝ)|)

theorem w506676 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.v345744 ℓ (w560912.v777704 U) (w560912.v777704 U') = A.w640768 ℓ U U' := by
  have hU : w510657 (w560912.v777704 U : A.M.F) 1 ((1 : ℕ) : ℝ) := w438137.2 (w211319 U)
  have hU' : w510657 (w560912.v777704 U' : A.M.F) 1 ((1 : ℕ) : ℝ) := w438137.2 (w211319 U')
  rw [v746865.w844771 ℓ one_pos hU hU']
  simp only [w510657.w823686 one_pos hU hU']
  simp only [Nat.cast_one, div_one, Nat.floor_one, mul_one, one_mul]
  rw [show Finset.Ioc (-2 : ℤ) 2 = {-1, 0, 1, 2} by decide,
    show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
  have r1 : (A.pl ℓ).T.rel (A.w199037 ℓ (⊤ : A.M.Sub Unit)) (A.w199037 ℓ ⊤ ⊔ A.w199037 ℓ U) = 0 :=
    (A.pl ℓ).T.w644840 le_sup_left
  have r2 :
      (A.pl ℓ).T.rel (A.w199037 ℓ (⊤ : A.M.Sub Unit)) (A.w199037 ℓ U' ⊔ (A.w199037 ℓ ⊤ ⊔ A.w199037 ℓ U)) = 0 :=
    (A.pl ℓ).T.w644840 (le_sup_left.trans le_sup_right)
  have w080042 : ∀ S : A.M.Sub Unit, (A.pl ℓ).T.rel (A.w199037 ℓ S) (A.w199037 ℓ S) = 0 := fun S =>
    (A.pl ℓ).T.w644840 le_rfl
  simp [w560912.w340612]
  rw [r1, r2, ite_eq_left (by norm_num), v746865.w422231, bot_sup_eq, bot_sup_eq, w080042, sup_comm U' U,
    sup_comm (A.w199037 ℓ U') (A.w199037 ℓ U)]
  simp [v746865.w640768]

theorem w929780 {U U' : A.M.Sub Unit} (h : A.v968609 U) (h' : A.v968609 U') (t : ℝ≥0) (c c' : ℝ) :
    d.w354763 ((t • w560912.v777704 U).v933416 c) ((t • w560912.v777704 U').v933416 c') =
      t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U') := by
  have w046396 : (t • w560912.v777704 U).v933416 c ⊞₂ (t • w560912.v777704 U').v933416 c' =
      (t • (w560912.v777704 (U ⊔ U') ⊞₂ w560912.v777704 (U ⊓ U'))).v933416 (c' + c) := by
    rw [w560912.w861523, w903466.w661912 (t • w560912.v777704 U) ((t • w560912.v777704 U').v933416 c'),
      w560912.w861523, w560912.w028171, w903466.w661912 (t • w560912.v777704 U') (t • w560912.v777704 U),
      ← w903466.w658576, w560912.w704797]
  have hsup := v746865.w842092 h h'
  have hinf := v746865.w067405 h h'
  have hD : d.D ((t • w560912.v777704 U).v933416 c ⊞₂ (t • w560912.v777704 U').v933416 c') =
      -(t * (d.deg (U ⊔ U') + d.deg (U ⊓ U'))) := by
    rw [w046396, d.w179796,
      w417725 d (v746865.w152852.v777704 hsup) (v746865.w152852.v777704 hinf) (w211319 _) (w211319 _)
      (w838355 inf_le_sup), d.w086212, d.w086212]
    ring
  have hcol : ∀ ℓ : Nat.Primes,
      A.v345744 ℓ ((t • w560912.v777704 U).v933416 c) ((t • w560912.v777704 U').v933416 c') =
      t * A.w640768 ℓ U U' := fun ℓ => by rw [v746865.w195639, v746865.w094154, w506676]
  simp only [v622112.w354763, hD, d.w179796, d.w086212, hcol, mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem w866923 (w971534 : A.w152852 y) (hy : w904492.w327685 y ρ) (a : ℝ≥0) : ∃ w, A.w152852 w ∧ d.D w ≤ d.D y ∧
    dist w (y.v311397 a).w219048 ≤ 2 ∧ w904492.w327685 w (2 * ⌈(a : ℝ)⌉₊) ∧ w840016 w y := by
  have hm := w352097.w136977 A
  set n := ⌈(a : ℝ)⌉₊
  have hx : w904492.w327685 (y.v311397 n) n := w352097.w755830 hy n
  set m := (y.v311397 n).v463997 with w358442
  have hmn : |m| ≤ n := w352097.w002544 hm hx.w694196 (Nat.cast_nonneg _)
  have k₁ : -m ≤ (⌈-m⌉ : ℤ) := Int.le_ceil _
  have k₂ : ((⌈-m⌉ : ℤ) : ℝ) < -m + 1 := Int.ceil_lt_add_one _
  refine ⟨(y.v311397 n).v933416 (⌈-m⌉ : ℤ), (w971534.v311397 n).v933416 _, ?_, ?_, ?_,
    (w382539 y n).v933416 _⟩
  · rw [w352097.w577488]; exact d.w969329 w971534 n
  · have e₁ : dist ((y.v311397 n).v933416 (⌈-m⌉ : ℤ)) (y.v311397 n).w219048 ≤ 1 := by
      rw [← w560912.w859308 hm (y.v311397 n) (⌈-m⌉ : ℤ), w352097.w979750 hm]
      simp only [w560912.w669734, hm, mul_one, ← w358442]
      rw [abs_le]; constructor <;> linarith
    have e₂ : dist (y.v311397 n).w219048 (y.v311397 a).w219048 ≤ 1 := by
      refine (w560912.w473092 hm _ _).trans ((w352097.w052537 hm y _ _).trans ?_)
      have c₁ : (a : ℝ) ≤ n := Nat.le_ceil _
      have c₂ : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one a.coe_nonneg
      push_cast
      rw [abs_le]; constructor <;> linarith
    linarith [dist_triangle ((y.v311397 n).v933416 (⌈-m⌉ : ℤ)) (y.v311397 n).w219048 (y.v311397 a).w219048]
  · refine (hx.v933416 _).v558824 ?_
    rw [abs_le] at hmn
    have v₁ : -(n : ℤ) ≤ ⌈-m⌉ := by exact_mod_cast (show -(n : ℝ) ≤ (⌈-m⌉ : ℤ) by linarith)
    have v₂ : ⌈-m⌉ < (n : ℤ) + 1 := by exact_mod_cast (show ((⌈-m⌉ : ℤ) : ℝ) < n + 1 by linarith)
    omega

end w075803

end w357961.w075803.w885143
