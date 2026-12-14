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

private theorem w943645 (hY : v631890.w937865 r Y) (w512847 : v631890.w937865 r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (v631890.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => w512847.anti h) fun h => w512847.anti h
  have main := v631890.w595259 hY w512847 (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem w766951 (hY : v631890.w937865 r Y) (w512847 : v631890.w937865 r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (v631890.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (w943645 hY w512847 h0 hc χ h₀)
  have neg := w943645 hY w512847 h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section w199009
variable {K : Type} [Field K] {M : w322504.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem w789285 (h : w904492.w327685 y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem w628945 (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ') (hc : w496816 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := w438137.2 (h.mono (Nat.le_add_right ρ ρ'))
  have w008352 := w438137.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.w616492 one_pos floor.le
  obtain ⟨w512847, top'⟩ := w008352.w616492 one_pos floor.le
  have merge := w766951 hY w512847 (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.w823686 one_pos w008352 i
  simp only [floor] at conv
  simp only [v631890.conv, ← conv] at merge
  have wide := w789285 h φ ρ'
  have w734398 := w789285 h' φ ρ
  have w323774 := w789285 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at w734398
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at w323774
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, w734398, w323774] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem w211319 (U : M.Sub Unit) : w904492.w327685 (w560912.v777704 U : M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by simp), w560912.w768250 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [w560912.w340612, low, high]
end w199009

section w175802
variable {L : Type*} [w694147 L] {y y' w w' : w560912 L}

def w840016 (w y : w560912 L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem w840016.w957266 (h : w840016 w y) (h' : w840016 w' y') (hc : w496816 y y') : w496816 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem w840016.v933416 (h : w840016 w y) (c : ℝ) : w840016 (w.v933416 c) y := fun a => h (a - c)

theorem w382539 (y : w560912 L) (a : ℝ≥0) : w840016 (y.v311397 a) y := fun b => by
  rw [w560912.w664324]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem w508920 (y : w560912 L) (t : ℝ≥0) : w840016 (t • y) y := fun b => by
  rw [w560912.v050755, w560912.w994537, w560912.w683294]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem w838355 {U U' : L} (h : U' ≤ U) : w496816 (w560912.v777704 U) (w560912.v777704 U') := fun a b => by
  rw [w560912.w340612, w560912.w340612]
  split_ifs <;> simp [h]
end w175802

section w075803
variable {A : v746865} (d : v622112 A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem w135169 (w971534 : A.w152852 y) (h : w904492.w327685 y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.w115126, d.w772610] using d.w431786 (v746865.v001272.triv A) w971534 h

theorem w417725 (w971534 : A.w152852 y) (w197121 : A.w152852 y') (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ') (hc : w496816 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [w135169 d (w971534.box w197121) (h.box h'), w135169 d w971534 h, w135169 d w197121 h', w628945 h h' hc, neg_add]

theorem w820902 (h : w904492.w327685 y ρ) (h' : w904492.w327685 y' ρ') (hc : w496816 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.w731718 (y ⊞₂ y') z (ρ + ρ') r t = d.w731718 y z ρ r t + d.w731718 y' z ρ' r t :=
  w628945 h h' hc fun U =>
    d.w592511 (v746865.w258429 z r) (w872344 t r) U - w322504.w553964 U * (z.v463997 * Real.log |(t : ℝ)|)

theorem w506676 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.v345744 ℓ (w560912.v777704 U) (w560912.v777704 U') = A.w640768 ℓ U U' := by
  have m := w438137.2 (w211319 U)
  have m' := w438137.2 (w211319 U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have w089088 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [v746865.w844771 ℓ one_pos m m']
  simp only [m.w823686 one_pos m', div_one, Nat.floor_natCast, levels, w089088]
  norm_num [w560912.w340612, v746865.w422231, v746865.w640768]
  rw [(A.pl ℓ).T.w644840 le_sup_left, (A.pl ℓ).T.w644840 (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.w644840 le_rfl, sup_comm U', sup_comm (A.w199037 ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem w929780 {U U' : A.M.Sub Unit} (h : A.v968609 U) (h' : A.v968609 U') (t : ℝ≥0) (c c' : ℝ) :
    d.w354763 ((t • w560912.v777704 U).v933416 c) ((t • w560912.v777704 U').v933416 c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U') := by
  have box : (t • w560912.v777704 U).v933416 c ⊞₂ (t • w560912.v777704 U').v933416 c' =
      (t • (w560912.v777704 (U ⊔ U') ⊞₂ w560912.v777704 (U ⊓ U'))).v933416 (c' + c) := by
    rw [w560912.w861523, w661912, w560912.w861523, w661912, w560912.w028171, ← w658576, w560912.w704797]
  have chain := w417725 d (v746865.w152852.v777704 (h.sup h')) (v746865.w152852.v777704 (h.inf h')) (w211319 _) (w211319 _)
    (w838355 inf_le_sup)
  simp only [v622112.w354763, box, d.w179796, chain, d.w086212, v746865.w195639, v746865.w094154, w506676,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem w866923 (w971534 : A.w152852 y) (hy : w904492.w327685 y ρ) (a : ℝ≥0) : ∃ w, A.w152852 w ∧ d.D w ≤ d.D y ∧
    dist w (y.v311397 a).w219048 ≤ 2 ∧ w904492.w327685 w (2 * ⌈(a : ℝ)⌉₊) ∧ w840016 w y := by
  have hm := w352097.w136977 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.v311397 n).v463997
  have mean : |m| ≤ n := w352097.w002544 hm (w560912.w750666 y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.v311397 n).v933416 (⌈-m⌉ : ℤ), (w971534.v311397 n).v933416 _, (w352097.w577488 d _ _).trans_le (d.w969329 w971534 n),
    ?_, ((w352097.w755830 hy n).v933416 _).mono (by omega), (w382539 y n).v933416 _⟩
  have shift : dist ((y.v311397 n).v933416 (⌈-m⌉ : ℤ)) (y.v311397 n).w219048 ≤ 1 := by
    have e : (y.v311397 n).v933416 (⌈-m⌉ : ℤ) = (y.v311397 n).w219048.v933416 (⌈-m⌉ + m) := by
      rw [w560912.w219048, w560912.w028171]
      congr 1
      ring
    rw [e, w560912.w287306 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.v311397 n).w219048 (y.v311397 a).w219048 ≤ 1 := by
    refine (w560912.w473092 hm _ _).trans ((w352097.w052537 hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.v311397 n).v933416 (⌈-m⌉ : ℤ)) (y.v311397 n).w219048 (y.v311397 a).w219048]
end w075803

end w357961.w075803.w885143
