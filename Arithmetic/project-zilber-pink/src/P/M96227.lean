import P.M79764
import P.M31836

set_option autoImplicit false
set_option linter.all false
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
theorem w682494 (w166225 : w556393) (lin : w013658) {L : w148367 n} {J₀ : Fin n → ℝ} {c : v748001 L J₀ g m} (h₀ : J₀ ∈ w715738 L) {R : ℕ} (b : w524132 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, w384056 R (c.ρ i a b)) (h2 : ∀ i a b, w384056 R (c.z i a b)) {a : w467740 g}
    (z : a ∈ w070671 c.v674267) (h : w217070 (M * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, w217210 M X 1 ∧ w287700 c a (X.map (Int.cast : ℤ → ℝ)) := by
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
      w258383 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + M * s i : ℤ)) + w982633 ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (w512826 c _).1 ((((w166225 g).2.2 c.v674267).2.1 (w391106 ℚ a (c.ρ j))).1 (by
      rw [w150506]
      exact nz z _ (Submodule.subset_span ⟨_, (w512826 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : v460876 g ℤ →+* v460876 g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, w391106 ℚ a (c.ρ j) = c.ρ j + (M * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : w622489 ℚ a = 1 + (M * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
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
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + M * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := w571598 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show w258383 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]
theorem w287092 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (w285968 : w129794) (w924829 : w311857) (w811016 : w753698) (w599009 : w997614) (p : w188430) (o : w242089) :
    w013658 → w277387 → w299695.w568835 → w399838.w651187.w338608 := by
  rintro lin w807418 w222901 D g m c R w962180 sz ⟨t, t0, t1, red⟩ τ w384715
  obtain ⟨N, n1, w570428⟩ := w807418 D g m c R w962180 sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := w962180
  obtain ⟨w011638, w566685, h1, h2⟩ := sz
  have w097175 : ∀ {q}, w384056 R q → w384056 (E 1 R) q := fun h => ⟨w718892 1 h.1, w718892 1 h.2⟩
  have w080042 := fun M a => w682494 (M := M) w166225 lin D.mem (b.E 1) (w299695.w938564 b ((((Le.v570375 w011638).add (.v570375 w011638)).mul ((Le.v570375 w011638).add (.v570375 w011638)) :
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
    up (v791119 (k := 16) b (w236842 u1 w780697 w991243 u4 n1)), fun M _ w654583 δ h x₀ hx x' hx' e => ?_⟩
  have z : δ ∈ w070671 c.v674267 := Subgroup.subset_closure (dl δ (τ x₀) (fun i j => (Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).mul_right _)).trans (h i j))
    (w384715 x₀ hx).1 (e ▸ (w384715 x' hx').1))
  replace h : w217070 (M * (x ! * y !)) δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((mul_comm M _).dvd.trans
    (Nat.mul_dvd_mul_right ((dvd_mul_left _ 3).mul_left _) M))).trans (h i j)
  obtain ⟨X, cg, hX⟩ := w080042 M δ z h
  obtain ⟨X', -, hX'⟩ := w080042 M δ⁻¹ (inv_mem z) (w506522 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((w653044 D.mem (w173432 hX hX') (by rw [mul_inv_cancel]; exact w560915)).trans w533388.symm))
  have w109143 := w058066 D.mem l1 w079641 p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨w109143, cg⟩, Subgroup.subset_closure ⟨w109143, fun i j => (Int.natCast_dvd_natCast.2 w654583).trans (cg i j)⟩, fun y hy => ?_⟩
  have v1 := w384715 _ (w109143.2.subset ⟨y, hy, rfl⟩)
  have v2 := w744817 D.mem l1 w079641 p hX (w384715 y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)
end w399838.B.w639392
