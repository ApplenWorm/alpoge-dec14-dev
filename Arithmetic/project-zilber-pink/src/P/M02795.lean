import Mathlib
import P.M22481
import P.M14856

set_option autoImplicit false
namespace w399838.w293061.v129527
open Polynomial w810138.w250134 w581521.H.w083615

def w151306 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 7 * w151306 n + 2

theorem w587982 : ∀ n, w578655 n (w151306 n)
  | 0 => w581521.H.w083615.v929462
  | n + 1 => w581521.H.w083615.v791119 (w587982 n)

theorem w882642 (n : ℕ) : w151306 n + 1 ≤ 2 * 7 ^ n := by
  induction n with
  | zero => simp [w151306]
  | succ n ih => rw [w151306, pow_succ]; omega

theorem w950170 {n R : ℕ} (hR : 65536 ≤ R) (hn : n ≤ R) : 5 * w151306 n ≤ w299695.E 2 R := by
  have a1 := w882642 n
  have a2 : 7 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have a3 : 5 * w151306 n ≤ 2 ^ (4 * (n + 1)) := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_succ]
    omega
  have w560602 : 4 * (n + 1) ≤ 2 ^ R := by
    have := w299695.v032406 (x := R) hR
    nlinarith
  have w531508 : 2 ^ 2 ^ R ≤ w299695.E 2 R := by
    refine le_trans ?_ (w299695.w848451 (show 1 ≤ 2 by norm_num) R)
    change 2 ^ 2 ^ R ≤ w299695.E (0 + 1) R
    rw [w299695.w781078, w299695.w360356]
    refine le_trans ?_ (w299695.w249048 (show 2 ≤ R by omega) R)
    exact le_of_eq rfl
  exact a3.trans ((Nat.pow_le_pow_right two_pos w560602).trans w531508)

theorem w212951 {n c : ℕ} (h : w578655 n c) : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
    (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, w810138.w250134.w357067 T (x i) Y (2 ^ Y)) →
    Module.finrank (w810138.w250134.v436134 T) (IntermediateField.adjoin (w810138.w250134.v436134 T) (Set.range x)) ≤ Y → (∀ φ : w810138.w250134.w377109 T →+* ℂ, ∃ i, w810138.w250134.val φ (x i) ≠ 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ (5 * c) ∧ ∀ 𝔪 : Ideal (w810138.w250134.w455416 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : w810138.w250134.w455416 T) ∈ 𝔪 :=
  fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (w810138.w250134.v436134 T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (w810138.w250134.v436134 T) (Set.range x)
  haveI : FiniteDimensional (w810138.w250134.v436134 T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have w274113 : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have w247127 : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have w223984 : ∀ a, w810138.w250134.w357067 T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (w810138.w250134.w357067.v078602 _ fun i _ => ((w810138.w250134.w357067.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (w569586 hY a (w247127 i) hκ).1) (by positivity))).mono le_rfl (w569586 hY a le_rfl hκ).2
  have y2 : ∀ a, v957260 T (y a) ≤ Y := fun a => by
    haveI : Module.Free (w810138.w250134.v436134 T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (w274113 i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have w501625 : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      w810138.w250134.val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * w810138.w250134.val φ (v i) := fun F _ A φ v w573381 a => by
    rw [v082918 φ _ fun i _ => mul_mem (natCast_mem _ _) (w573381 i)]
    exact Finset.sum_congr rfl fun i _ => by rw [v939105 φ (natCast_mem _ _) (w573381 i), v009364, Nat.cast_pow]
  choose p p1 p2 w042049 w182631 using fun a => v783589.v371353 _ L T hT (y a) (w223984 a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, w418758 ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (w182631 a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (w223984 a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have w915672 : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (w632775.v750528 _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := w623496 (Fin.val_injective.comp (Fintype.equivFin κ).injective) w247127
      (Finset.univ.image fun (ι : E →ₐ[w810138.w250134.v436134 T] L) i => w810138.w250134.val φ (ι ⟨x i, w274113 i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (w810138.w250134.v436134 T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (w632775.v750528 _ L T hT ℂ).2 φ ((p a).map (w059768 T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact w713358 _ (w113124 T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show w810138.w250134.val φ (w059768 T _) = _ from w921950 φ (w113124 T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := w178173 (K := w810138.w250134.v436134 T) (y a)
    rw [w042049, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ w810138.w250134.w377109 T) => w132351 (g : L →+* L) (w521144 g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((w273828 _ (h1 i).w564880).trans (w273828 φ (g1 _ (h1 i).w564880)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (w501625 ℂ _ φ _ (fun i => g1 _ (h1 i).w564880) a).symm.trans r2
  obtain ⟨N, n1, w570428, w074350⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 w915672
  refine ⟨N, n1, pow_mul Y 5 c ▸ w570428, fun 𝔪 w944744 hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (w810138.w250134.w455416 T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have w997924 : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (w810138.w250134.w455416 T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (w997924 _).1 ((map_natCast ψ N).trans (w074350 _ (fun i => w810138.w250134.val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (w059768 T) (y a) = 0 := by rw [← eval_map, w042049, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, w059768 T ((p a).coeff k) ∈ w810138.w250134.w455416 T := fun k => w713358 _ (w237514 T) _
  have w694113 : w810138.w250134.val ψ (y a) = 0 := (w501625 _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [w273828 ψ (h1 i).1, (w997924 _).2 (hx i _), mul_zero])
  have w033666 := congrArg (w810138.w250134.val ψ) e1
  rw [eval₂_eq_sum_range, v082918 ψ _ fun k _ => mul_mem (e2 k) (pow_mem (w223984 a).1 k), Finset.sum_range_succ'] at w033666
  simp only [v939105 ψ (e2 _) (pow_mem (w223984 a).1 _), v855644 ψ (w223984 a).1, w694113] at w033666
  rw [← w921950 ψ (w237514 T)]
  simpa using w033666

theorem w175625 : w435170 := fun n R hR hn L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  obtain ⟨N, n1, w570428, w074350⟩ := w212951 (w587982 n) L T κ x Y hT hY hκ h1 h2 h3
  exact ⟨N, n1, w570428.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (w950170 hR hn))), w074350⟩

end w399838.w293061.v129527
