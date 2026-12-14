import P.M83427
import P.M62636
import P.M09712
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.E.w541783
open Matrix Filter Topology w581521.L
open w692049 (w277309)
variable {n : ℕ} {L : w148367 n}

theorem v873229 (A : w427199 n ℤ) (m : ℕ) : ∃ C : w427199 n ℤ, (1 + (3 : ℤ) • A) ^ m - 1 = ((m : ℤ) • 1 + (3 : ℤ) • C) * ((3 : ℤ) • A) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, e⟩ := ih
    refine ⟨C + ((m : ℤ) • 1 + (3 : ℤ) • C) * A, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq e]
    simp only [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, smul_add, add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

theorem v310244 (C : w427199 n ℤ) {m : ℕ} (h : ¬ 3 ∣ m) : (((m : ℤ) • 1 + (3 : ℤ) • C : w427199 n ℤ)).det ≠ 0 := fun e => by
  have e1 := (Int.castRingHom (ZMod 3)).map_det ((m : ℤ) • 1 + (3 : ℤ) • C : w427199 n ℤ)
  have e2 : (Int.castRingHom (ZMod 3)).mapMatrix ((m : ℤ) • 1 + (3 : ℤ) • C : w427199 n ℤ) = (m : ZMod 3) • 1 := by
    rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3) 3,
      show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_smul, add_zero, Int.cast_natCast]
  rw [e, map_zero, e2, det_smul, det_one, mul_one] at e1
  exact h ((ZMod.natCast_eq_zero_iff m 3).1 (w314030 e1.symm))
where w314030 {x : ZMod 3} {k : ℕ} (h : x ^ k = 0) : x = 0 := eq_zero_of_pow_eq_zero h

variable {K : Type} [Field K] [CharZero K]

theorem w624511 (S T : w427199 n ℤ) (h : S.det ≠ 0) (b : w295602 n K) (e : (Int.castRingHom K).mapMatrix (S * T) *ᵥ b = 0) :
    (Int.castRingHom K).mapMatrix T *ᵥ b = 0 := by
  rw [map_mul, ← mulVec_mulVec] at e
  refine eq_zero_of_mulVec_eq_zero ?_ e
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.2 h

theorem w410811 (b : w295602 n K) (m : ℕ) : m ≠ 0 → ∀ A : w427199 n ℤ, (Int.castRingHom K).mapMatrix ((1 + (3 : ℤ) • A) ^ m - 1) *ᵥ b = 0 →
    (Int.castRingHom K).mapMatrix ((3 : ℤ) • A) *ᵥ b = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 A e
    by_cases h : 3 ∣ m
    · obtain ⟨m, rfl⟩ := h
      have w694113 : (1 + (3 : ℤ) • A) ^ 3 = 1 + (3 : ℤ) • ((((1 : ℕ) : ℤ) • 1 + (3 : ℤ) • (A + A * A)) * ((3 : ℤ) • A)) := by
        simp only [pow_succ, pow_zero, Nat.cast_one, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
        module
      rw [pow_mul, w694113] at e
      have w033666 := ih m (by omega) (by omega) _ e
      rw [map_zsmul, smul_mulVec, ← Int.cast_smul_eq_zsmul K, smul_eq_zero_iff_right (by norm_num)] at w033666
      exact w624511 _ _ (v310244 _ (by norm_num)) b w033666
    · obtain ⟨C, e1⟩ := v873229 A m
      rw [e1] at e
      exact w624511 _ _ (v310244 C h) b e

def w271790 (V : Set (w295602 n K)) (V' : Submodule K (w295602 n K)) : Submodule K (w427199 n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V'}
  add_mem' h h' x m := by rw [add_mulVec]; exact V'.add_mem (h x m) (h' x m)
  zero_mem' x _ := by rw [zero_mulVec]; exact V'.zero_mem
  smul_mem' c _ h x m := by rw [smul_mulVec]; exact V'.smul_mem c (h x m)

theorem w877267 (γ : w473129 n) : (w277309 γ.1).map (Rat.cast : ℚ → K) = w656176 K γ := by
  ext i j; simp [w277309]

theorem w683787 {Γ : Subgroup (w473129 n)} (h : ∀ x, ad L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = w277309 γ.1 - 1})
    (S : Submodule K (w427199 n K)) (hS : ∀ γ ∈ Γ, w656176 K γ - 1 ∈ S) (y : w295602 n K) : ad L K y ∈ S := by
  have k : ∀ A ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = w277309 γ.1 - 1}, (Rat.castHom K).mapMatrix A ∈ S := fun A m => by
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨γ, m, rfl⟩ := m
      rw [map_sub, map_one]
      have := hS γ m
      rwa [← w877267] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul c A _ a =>
      have : (Rat.castHom K).mapMatrix (c • A) = (c : K) • (Rat.castHom K).mapMatrix A := by ext i j; simp
      rw [this]; exact S.smul_mem _ a
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  convert k _ (h (Pi.single i 1)) using 1
  ext p q
  simp [ad, Matrix.sum_apply, Pi.single_apply]

variable {l : ℕ} [Fact l.Prime]

theorem w107538 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) (X : w427199 n ℚ_[l]) (t : ℕ → ℚ_[l]) (a : ℕ → w427199 n ℚ_[l])
    (h : ∀ i, t i ≠ 0 ∧ w954675 L (1 + t i • a i)) (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 X)) :
    ∃ y, X = ad L ℚ_[l] y := by
  refine w492796 w513829 fun x => ?_
  have c0 : Continuous (ad L ℚ_[l]) := (w447472 L ℚ_[l]).continuous_on_pi
  have c1 : Continuous fun A : w427199 n ℚ_[l] => ad L ℚ_[l] (A *ᵥ x) := c0.comp (continuous_id.matrix_mulVec continuous_const)
  have t1 := (c1.tendsto X).comp ha
  have t2 := ((ha.mul_const (ad L ℚ_[l] x)).sub (ha.const_mul (ad L ℚ_[l] x))).sub (ht.smul (t1.mul ha))
  rw [zero_smul, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  refine smul_right_injective _ (h i).1 ?_
  have e := (h i).2 x
  simp only [add_mulVec, one_mulVec, smul_mulVec, w512220, w758509, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm] at e
  simp only [Function.comp]
  linear_combination (norm := module) e

open w590302

variable (l) in
def v424036 (Γ : Subgroup (w473129 n)) : Submonoid (w427199 n ℚ_[l]) where
  carrier := {g | ∃ γ ∈ Γ, g = w656176 ℚ_[l] γ}
  one_mem' := ⟨1, Γ.one_mem, w533388.symm⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨δ, m', rfl⟩
    exact ⟨_, Γ.mul_mem m m', (w283727 γ δ).symm⟩

theorem w487894 (Γ : Subgroup (w473129 n)) : w488775 (v424036 l Γ) := by
  rintro _ ⟨γ, m, rfl⟩
  exact ⟨(w968726 zero_le_one).2 fun i j => Padic.norm_int_le_one _, _, ⟨_, Γ.inv_mem m, rfl⟩, w619373 γ⟩

theorem w955998 : w122920 := by
  intro D l _ Γ le sp
  have w109143 : ∀ γ ∈ Γ, w323984 D.L D.y₀ γ ∧ w217210 3 γ.1 1 := fun γ m => ((w229411 D 3).1 γ).1 (le m)
  have hm : ∀ g ∈ v424036 l Γ, w954675 D.L g := by
    rintro _ ⟨γ, m, rfl⟩
    exact w787498 (w109143 γ m).1
  have w236842 := w487894 (l := l) Γ
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℚ_[l] (w295602 D.n ℚ_[l]), ∀ x, x ∈ W ↔ w599387 l (v424036 l Γ) (ad D.L ℚ_[l] x) :=
    ⟨(v833398 l (v424036 l Γ)).comap (w447472 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] y ∈ w271790 (W : Set (w295602 D.n ℚ_[l])) W := w683787 sp _ fun γ m x w382937 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 ?_) w382937
    rw [w490301 (w109143 γ m).1]
    exact ((hW x).1 w382937).conj w236842 ⟨γ, m, rfl⟩ ⟨_, Γ.inv_mem m, rfl⟩ (w619373 γ).1
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o W, b = 0 := fun b w841755 => by
    have w456038 : ∀ w ∈ W, ad D.L ℚ_[l] w *ᵥ b = 0 := fun w w383109 =>
      eq_zero_of_mulVec_eq_zero (w084195 (R := ℚ_[l]) D.mem) (funext fun i => by
        have e := w519622 (L := D.L) w (Pi.single i 1) b
        rw [w605519, neg_dotProduct, (w802905 W b).1 w841755 _ (id _ w w383109), neg_inj] at e
        simpa using e.symm)
    have w475049 : ∀ y, ad D.L ℚ_[l] y ∈ w271790 {b} ⊥ := w683787 sp _ fun γ m x w382937 => by
      obtain rfl : x = b := w382937
      obtain ⟨j, w271445, w732350⟩ := w857491 w236842 ⟨γ, m, rfl⟩ (pow_pos (w575353 (l := l)) 2)
      obtain ⟨a, X, a1, a2, a3⟩ := w553964 (l := l) w732350.le
      have w845128 : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ v424036 l Γ := fun k => by
        rw [a1]; exact pow_mem (pow_mem (show w656176 ℚ_[l] γ ∈ v424036 l Γ from ⟨γ, m, rfl⟩) j) _
      obtain ⟨w, rfl⟩ := w107538 D.mem X _ a (fun k => ⟨pow_ne_zero k w702372, hm _ (w845128 k)⟩) w978236 a2
      have e1 := a3 (of fun i _ => x i) (Matrix.ext fun i _ => congrFun (w456038 w ((hW w).2 (w599387.w716053 w845128 a2))) i)
      have e2 : (w656176 ℚ_[l] γ ^ j - 1) *ᵥ x = 0 := funext fun i => congrFun (congrFun e1 i) i
      choose A hA using (w109143 γ m).2
      have w694113 : γ.1 - 1 = (3 : ℤ) • (of A : w427199 D.n ℤ) := Matrix.ext fun p q => hA p q
      have w033666 := w410811 x j w271445.ne' (of A) (by rw [← w694113, add_sub_cancel, map_sub, map_pow, map_one]; exact e2)
      rw [← w694113, map_sub, map_one] at w033666
      exact w033666
    refine w128633 D.mem (w307637 fun u v => ?_)
    rw [w605519, show ad D.L ℚ_[l] v *ᵥ b = 0 from w475049 v b rfl, neg_zero, zero_mulVec]
  have al : ∀ y, y ∈ W := fun y => by
    rw [← w538570 W, w802905]
    intro x w382937
    rw [z x w382937, zero_dotProduct]
  obtain ⟨ε, e0, h⟩ := w590302.w955998 (l := l) w236842 {g | w954675 D.L g} (fun g m x w382937 => (hm g m).mul w382937) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := w107538 D.mem X t a h1 h2 h3
    exact (hW y).1 (al y)
  refine ⟨ε, e0, fun g w412269 d ε' e' => ?_⟩
  obtain ⟨_, ⟨γ, m, rfl⟩, d'⟩ := h g w412269.2 ((w015743 e0).2 d).le ε' e'
  refine ⟨γ, m, ?_⟩
  rw [v734540, w877267]
  exact (w015743 e').1 d'

end w581521.E.w541783
