import P.M00159
import P.M68445
import P.M91524

set_option autoImplicit false
noncomputable section
namespace w399838.B.w639392
open Matrix Finset w174642 w174642.B w174642.w018707
open w810138 (w300491 v460876 w467740 Lie w613553 w662671 v232593 w499241 toR v886128 w668408 v804937 v972529 w556393 w129794 w311857 w753698 w997614 w496948 w217070 v699124 v987712 v354052)
open v805736 (w536022 w041377)
open v805736.w351696 (w346168 w990563 w212980 w506522)
open w299695 (w524132 E Le v791119 up w718892)
open w581521 (w148367 w715738 w217210)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}

theorem w029846 {ι : Type} {f : ι → ℚ} (h : ∀ i, w384056 B (f i)) : ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = B ! * f i ∧ |k i| ≤ (B ! * B : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd B.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)

theorem den (l1 : v804937) (w285968 : w129794) (w811016 : w753698) (w393090 : w810138.w645496.w434455) : w277387 := fun D g m c R ⟨b, _⟩ ⟨w011638, _, h1, h2⟩ => by
  obtain ⟨κ, w456038, w475049⟩ := w393090 g 1 one_pos R b w011638 (by rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) b))
  obtain ⟨N, n1, w570428⟩ := (w475049 c.v674267 c.τ₀ ((w811016 g _).2.1 _ (v620471 w285968 (w481098 c l1))).1).2 (R ! * R : ℕ) (Nat.cast_nonneg _) fun A a => by
    have s : ∀ Y ∈ c.v674267, (∀ i j, w384056 R (Y i j)) → Y ∈ Submodule.span ℚ {x | x ∈ (c.v674267 : Set (v460876 g ℚ)) ∧ ∃ z : v460876 g ℤ, x = w230523.w277309 z ∧
        ∀ i j, (|z i j| : ℝ) ≤ (R ! * R : ℕ)} := fun Y y h => by
      obtain ⟨k, e⟩ := w029846 (f := fun p : w613553 g × w613553 g => Y p.1 p.2) fun p => h _ _
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 R.factorial_ne_zero : (R ! : ℚ) ≠ 0)).1 (Submodule.subset_span
        ⟨c.v674267.smul_mem _ y, of fun i j => k (i, j), Matrix.ext fun i j => (e (i, j)).1.symm, fun i j => by exact_mod_cast (e (i, j)).2⟩)
    obtain ⟨x, w, rfl⟩ := (w512826 c A).1 a
    rw [SetLike.mem_coe, w698773, w232181]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.ρ i) (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)) (h1 i)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.z i) (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)) (h2 i)))
  have r := w299695.w633640 13 R
  refine ⟨N, (show N ≤ (R ! * R + 2) ^ κ by exact_mod_cast w570428).trans (up (v791119 (k := 13) b ?_)), n1⟩
  repeat' first | exact Le.v570375 r | exact Le.v570375 w456038 | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702

def w071842 (𝔨 : Lie g) (N B : ℕ) : Prop := ∃ v : w662671 g ℤ, (∀ a b, |v a b| ≤ B) ∧ ∀ A, v886128 (v987712 v A) ∈ 𝔨 ∧ (v886128 A ∈ 𝔨 → v987712 v A = (N : ℤ) • A)
theorem w150603 (s : ℤ) (A : v460876 g ℤ) : v886128 (s • A) = (s : ℚ) • v886128 A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem w200438 {𝔨 w395336 : Lie g} (w314287 : 0 < N) (p : w071842 𝔨 N B) (p' : w071842 w395336 N B) (l : (g + g) * (g + g) * (B * B) + N * B < M) {ε ε' : v460876 g ℤ}
    (h1 : w217070 M ε 1) (h2 : w217070 M ε' 1) (h : ∀ A ∈ w395336, v886128 ε * A * v886128 ε' ∈ 𝔨) : w395336 ≤ 𝔨 := fun X hX => by
  obtain ⟨v, b, p⟩ := p
  obtain ⟨v', b', p'⟩ := p'
  obtain ⟨C, rfl⟩ := w810138.w557246.w343131.1 h1
  obtain ⟨C', rfl⟩ := w810138.w557246.w343131.1 h2
  have n0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast w314287.ne'
  have k : ∀ A : v460876 g ℤ, v886128 A ∈ w395336 → (∀ i j, |A i j| ≤ B) → v886128 A ∈ 𝔨 := fun A a s => by
    obtain ⟨W, e⟩ : ∃ W, (1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C') = A + (M : ℤ) • W := ⟨C * A * (1 + (M : ℤ) • C') + A * C', by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
    have u := (p ((1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C'))).2 (by rw [w346168, w346168]; exact h _ a)
    rw [e] at u
    refine (𝔨.toSubmodule.smul_mem_iff n0).1 (w150603 N A ▸ (?_ : v987712 v A = (N : ℤ) • A) ▸ (p A).1)
    ext i j
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨N * W i j - v987712 v W i j, ?_⟩ ((abs_sub _ _).trans_lt ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (B * B : ℤ) fun q _ => (abs_mul _ _).trans_le
        (mul_le_mul (b _ _) (s _ _) (abs_nonneg _) (Nat.cast_nonneg _)))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (s i j) (abs_nonneg _)))).trans_lt ?_)))
    · have := congrFun₂ u i j
      simp only [v987712, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm (v _ _),
        ← mul_sum] at this ⊢
      linear_combination this
    simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.abs_cast]
    exact_mod_cast l
  obtain ⟨d, d0, A, e⟩ := v805736.w351696.w004446 X
  refine (𝔨.toSubmodule.smul_mem_iff d0).1 (e ▸ (𝔨.toSubmodule.smul_mem_iff n0).1 ?_)
  rw [← w150603, ← (p' A).2 (e ▸ w395336.smul_mem d hX), show v886128 (v987712 v' A) = ∑ q : w613553 g × w613553 g, (A q.1 q.2 : ℚ) • v886128 (of fun i j => v' (i, j) q) from
    Matrix.ext fun i j => by simp [v886128, v987712, Matrix.sum_apply, mul_comm]]
  refine sum_mem fun q _ => Submodule.smul_mem _ _ (k _ ?_ fun _ _ => b' _ _)
  rw [show (of fun i j => v' (i, j) q) = v987712 v' (of fun i j => if (i, j) = q then 1 else 0) from Matrix.ext fun i j => by simp [v987712]]
  exact (p' _).1
theorem w434053 (w079641 : v972529) (w924829 : w311857) (w811016 : w753698) (w599009 : w997614) {c : ℝ} {C : ℕ} (w222901 : w299695.w509102 g c C)
    (red : ∀ σ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (w810138.v089970 γ.1 σ)) {𝔥 : Lie g} {τ₀ : w300491 g} (a₀ : w668408 𝔥 τ₀) (hN : v699124 (𝔥 : Set (v460876 g ℚ)) N)
    (l : (g + g) * (g + g) * (C * N ^ 2 * (C * N ^ 2)) + N * (C * N ^ 2) < M) {δ : w467740 g} (w439957 : w217070 M δ.1 1) {τ : w300491 g} (hτ : τ ∈ v232593 𝔥)
    (hτ' : w810138.v089970 δ.1 τ ∈ v232593 𝔥) : w536022 𝔥 (w041377 δ) := fun A hA => by
  obtain ⟨-, -, w831843, -⟩ := (w811016 g τ₀).2.1 𝔥 a₀
  obtain ⟨a1, a2, -, w560602⟩ := w079641 g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : w467740 g), ∀ σ ∈ v232593 𝔥, v354052 c (w810138.v089970 α.1 σ) → ∃ 𝔨, w071842 𝔨 N (C * N ^ 2) ∧ ∀ X,
      X ∈ 𝔥 ↔ v886128 α.1 * X * v886128 α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := w599009 g _ (a2 α).1
    obtain ⟨𝔨, w391106⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ w391106
    have o := (f2 σ hσ.1).1 ((w831843 σ).1 hσ)
    obtain ⟨v, b, p⟩ := w222901 𝔨 _ N r (a1 _ _ ▸ o) (f1 α rfl N hN)
    refine ⟨𝔨, ⟨v, fun i j => by exact_mod_cast b i j, fun Y => ⟨(p Y).1, fun y => Matrix.ext fun i j => Int.cast_injective (α := ℝ) ?_⟩⟩,
      by rw [← Matrix.inv_eq_left_inv (w990563 α)]; exact w391106⟩
    simpa [v987712, v886128, -zsmul_eq_mul] using congrFun₂ (((w924829 g 𝔨 _ o).2.2.2.2.2 N v ⟨hN.1, p⟩).2.1 _ (Submodule.subset_span ⟨_, y, rfl⟩)) i j
  obtain ⟨𝔨, w456038, w475049⟩ := k γ _ hτ' hγ
  obtain ⟨w395336, w303567, w824431⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, w346168, ((w560602 _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have w693447 : ∀ α β : w467740 g, v886128 (α * β).1 = v886128 α.1 * v886128 β.1 := fun α β => w346168 _ _
  have le := w200438 hN.1 w456038 w303567 l (w212980 γ (w506522 w439957)) (w212980 γ w439957) fun X hX => by
    have i := w990563 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (w475049 _).1 ((w824431 (v886128 (γ * δ)⁻¹.1 * X * v886128 (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, w693447, mul_assoc] using this
  refine ⟨v886128 δ.1 * A * v886128 δ⁻¹.1, (w475049 _).2 (by
    simpa only [_root_.mul_inv_rev, w693447, mul_assoc] using le ((w824431 A).1 hA)), ?_⟩
  have : w041377 δ = (v886128 δ.1).map (Rat.castHom ℝ) := by ext i j; simp [w041377, v886128]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, w990563, mul_one]

theorem w886894 (w166225 : w556393) (lin : w013658) {L : w148367 n} {J₀ : Fin n → ℝ} {c : v748001 L J₀ g m} (h₀ : J₀ ∈ w715738 L) {R : ℕ} (b : w524132 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, w384056 R (c.ρ i a b)) (h2 : ∀ i a b, w384056 R (c.z i a b)) {a : w467740 g}
    (z : a ∈ w070671 c.v674267) (h : w217070 (3 * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, w217210 3 X 1 ∧ w287700 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (w613553 g × w613553 g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have w691979 : ∀ u p, (A *ᵥ u) p = (w258383 ℚ c (u ∘ .inl) + w982633 ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, w698773, w232181, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (w258383 ℚ c x + w982633 ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := w845838 c h₀ (w384556 c _) (w384556 c _) (Matrix.ext fun i j => (w691979 (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (w691979 _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (w691979 (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := w029846 (f := fun p : Fin n × w613553 g × w613553 g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := w029846 (f := fun p : Fin n × w613553 g × w613553 g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := w810138.w557246.w343131.1 h
  have r : ∀ j, c.ρ j = w258383 ℚ c (Pi.single j 1) + w982633 ℚ c 0 := fun j => by
    rw [map_zero, add_zero, w258383, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), w391106 ℝ a (toR (c.ρ j)) =
      w258383 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + 3 * s i : ℤ)) + w982633 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (w512826 c _).1 ((((w166225 g).2.2 c.v674267).2.1 (w391106 ℚ a (c.ρ j))).1 (by
      rw [w150506]
      exact nz z _ (Submodule.subset_span ⟨_, (w512826 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : v460876 g ℤ →+* v460876 g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, w391106 ℚ a (c.ρ j) = c.ρ j + (3 * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : w622489 ℚ a = 1 + (3 * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have w694113 : w391106 ℚ a (c.ρ j) = c.ρ j + (w622489 ℚ a * c.ρ j - c.ρ j * w622489 ℚ a) * w622489 ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), w144626, mul_one, add_sub_cancel, w170962]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [w694113, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = w622489 ℚ a⁻¹ from rfl]
      generalize w622489 ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← w150506, e, w083930, w030402, w922917]
    refine congrArg (w258383 ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + 3 * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := w571598 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show w258383 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem w236842 {T w x y : ℕ} (u1 : y ≤ T) (w780697 : x ≤ T) (w991243 : w ≤ T) (u4 : g ≤ T) (w801816 : N ≤ T) :
    Le 99 T (((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !))) :=
  have a : Le 3 T (g + g) := (Le.v570375 u4).add (.v570375 u4)
  have b : Le 3 T (w * N ^ 2) := (Le.v570375 w991243).mul (Le.pow (j := 0) (.v570375 w801816) .v952775)
  have c : Le 5 T (N * (w * N ^ 2)) := (Le.v570375 w801816).mul b.mono
  have d : Le 7 T (3 * (x ! * y !)) := Le.mul .v952775 ((Le.v576702 (j := 3) (.v570375 w780697)).mul (Le.v576702 (j := 3) (.v570375 u1)))
  (((((a.mul a).mul (b.mul b)).add c).add .v952775).mul d).mono
theorem v709014 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (w285968 : w129794) (w924829 : w311857) (w811016 : w753698) (w599009 : w997614) (p : w188430) (o : w242089) : w264408 := by
  rintro lin w807418 w222901 D g m c R w962180 sz ⟨t, t0, t1, red⟩ τ w384715
  obtain ⟨N, n1, w570428⟩ := w807418 D g m c R w962180 sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := w962180
  obtain ⟨w011638, w566685, h1, h2⟩ := sz
  have w097175 : ∀ {q}, w384056 R q → w384056 (E 1 R) q := fun h => ⟨w718892 1 h.1, w718892 1 h.2⟩
  have w080042 := fun a => w886894 w166225 lin D.mem (b.E 1) (w299695.w938564 b ((((Le.v570375 w011638).add (.v570375 w011638)).mul ((Le.v570375 w011638).add (.v570375 w011638)) :
    Le 2 R _).mono)) (w299695.w938564 b (((Le.v570375 nR).add (.v570375 w566685) : Le 1 R _).mono)) (fun _ _ _ => w097175 (h1 _ _ _))
    (fun _ _ _ => w097175 (h2 _ _ _)) (a := a)
  have dl := fun δ τ => w434053 w079641 w924829 w811016 w599009 (w222901 g t R b w011638 t0 t1) red (v620471 w285968 (w481098 c l1)) w570428 (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have w780697 : E 1 (E 1 R) ≤ E 16 R := up (w299695.w579519 1 1 R).le
  have w991243 : E 12 R ≤ E 16 R := up le_rfl
  have u4 := w718892 16 w011638
  generalize E 1 (E 1 R) = x at w080042 w780697
  generalize E 1 R = y, E 12 R = w at w080042 dl u1 w991243
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (v791119 (k := 16) b (w236842 u1 w780697 w991243 u4 n1)), fun δ h x hx x' hx' e => ?_⟩
  have z : δ ∈ w070671 c.v674267 := Subgroup.subset_closure (dl δ (τ x) (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (h i j))
    (w384715 x hx).1 (e ▸ (w384715 x' hx').1))
  replace h : w217070 _ δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (h i j)
  obtain ⟨X, cg, hX⟩ := w080042 δ z h
  obtain ⟨X', -, hX'⟩ := w080042 δ⁻¹ (inv_mem z) (w506522 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((w653044 D.mem (w173432 hX hX') (by rw [mul_inv_cancel]; exact w560915)).trans w533388.symm))
  have w109143 := w058066 D.mem l1 w079641 p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨w109143, cg⟩, fun y hy => ?_⟩
  have v1 := w384715 _ (w109143.2.subset ⟨y, hy, rfl⟩)
  have v2 := w744817 D.mem l1 w079641 p hX (w384715 y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end w399838.B.w639392
