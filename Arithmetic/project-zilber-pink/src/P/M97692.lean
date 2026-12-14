import P.M40368
import P.M46635
import P.M64595
import P.M55580
import P.M28108
import P.M62222
import P.M57956

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.w852646
open Matrix w581521 w581521.L w581521.w234091 w581521.w399875 w581521.w399875.Ab w581521.w234091.w006108
open w810138.w527224 (w488775 w385141)
open w810138.w527224.G (w006661 w267958 w083196 w292773 w021302 w379283 w283160)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] w399838.A w299695.E
variable {n : ℕ}
theorem w409448 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (κ : Type) [Fintype κ] (q : Fintype.card κ ≤ w608293) : ∃ c ≤ w399838.A 2 w608293, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  have hc := w399838.H.v185148 (K := (Fintype.card κ).factorial) le_rfl (Fintype.card κ)
  refine ⟨(Fintype.card κ).factorial + Fintype.card κ, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, w207706⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, w425015, w143137⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact w425015 (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (w143137 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert w207706.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem w841818 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (W K : w427199 n ℤ) (q : n ≤ w608293) (hC : ∀ p : Fin n × Fin n, max ‖W p.1 p.2‖ ‖K p.1 p.2‖ ≤ w608293) : ∃ c ≤ w399838.A 9 w608293,
    ∀ (τ : Type) (x : τ → w427199 n ℤ) (B : ℝ), 2 ≤ B → (∀ i, w488775 B (x i)) →
    (∀ u : w427199 n ℚ, (∀ i, Commute (w277309 (x i)) u) → (∀ z, (∀ i, Commute (w277309 (x i)) z) → (u * (w277309 W * zᵀ * w277309 K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : w427199 n ℤ), (∀ z, (∀ i, Commute (w277309 (x i)) (w277309 z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, w385141 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  have q0 : w608293 ≤ w608293 := le_rfl
  replace q := (Fintype.card_fin n).trans_le q
  obtain ⟨c, w087246, hc⟩ := w399838.w693945.v687841 (i := 3) (w409448 (w399838.w693945.w641148 w774495 (j := 1)) (Fin n × Fin n) (by
    rw [Fintype.card_prod]
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))
  obtain ⟨c₁, w105579, H⟩ := w399838.H.w220504 (w230523.Z.w267543 (Fin n) w608293 w774495 q)
  obtain ⟨a, w358612, ha⟩ : ∃ a ≤ w399838.A 2 w608293, ∀ B : ℝ, 2 ≤ B → 2 * Fintype.card (Fin n) * B ^ 1 ≤ B ^ a := ⟨2 * Fintype.card (Fin n) + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    w399838.H.v185148 (by push_cast; exact le_rfl) _⟩
  obtain ⟨k, w862949, hk⟩ : ∃ k ≤ w399838.A 5 w608293, ∀ B : ℝ, 2 ≤ B → Fintype.card (Fin n) * Fintype.card (Fin n) * w608293 * w608293 * B ^ ((a + 2) * c₁) ≤ B ^ k :=
    ⟨Fintype.card (Fin n) * Fintype.card (Fin n) * w608293 * w608293 + (a + 2) * c₁, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    w399838.H.v185148 (by push_cast; exact le_rfl) _⟩
  refine ⟨(k + a + 1) * c, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun τ x B hB hx nd => ?_⟩
  have w747348 := one_le_two.trans hB
  let S : Set (w427199 n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, w488775 (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : w488775 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact w006661 (w083196 (w267958 this (hx i)) (w267958 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : w427199 n ℚ, (∀ s ∈ S, (u * w277309 s).trace = 0) ↔ ∀ i, Commute (w277309 (x i)) u := fun u => by
    have e : ∀ i a b, (u * w277309 (single a b 1 * x i - x i * single a b 1)).trace = (w277309 (x i) * u - u * w277309 (x i)) b a := fun i a b => by
      rw [← w918628, w277309, Matrix.map_sub _ Int.cast_sub, ← w277309, ← w277309, w418333, w418333, show w277309 (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have w942729 := (H (Submodule.span ℚ (w277309 '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, w066881⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (w277309 (x i)) (w277309 z)) ∧ w488775 ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ w747348 (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ w747348 (by omega))
    · exact (w267958 (w267958 (fun i j => (le_max_left _ _).trans (hC (i, j))) (w292773 (w006661 h (w230523.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ w747348 (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * w277309 s).trace = 0 := fun s m => (w801749 _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : w427199 n ℚ, (of (Function.curry u) * (w277309 W * zᵀ * w277309 K)).trace = ((w277309 K * of (Function.curry u) * w277309 W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (w230523.Z.w418647 ?_ (w942729 fun y hy => w230523.Z.w418647 (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [w418333, w418333]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => w066881 l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← w801749]
  · exact w918628 w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _
theorem w982198 (w924829 : F.w311857) {D : w063846} {R : ℕ} (z : w399838.H.w094225 D R) : ∃ c ≤ w399838.A 15 R, w837530.R.w680971 D c := by
  obtain ⟨c, q, hc⟩ := w399838.w693945.v687841 (i := 15) (w841818 (w399838.w693945.w641148 z.w641148 (j := 6)) (w825663 D.L ℤ).adjugate (w825663 D.L ℤ) (w399838.w693945.v381367 z.sz.1) fun p =>
    max_le (le_trans (show |(((w825663 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| ≤ |(((w825663 D.L ℤ).det * (w825663 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| by
      rw [Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (w084195 (R := ℝ) D.mem))))) ((w399838.H.G.w476996 z).w _ _))
      ((w399838.H.G.w476996 z).2.1 _ _))
  refine ⟨c, q, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := w112434 o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ w398963 (w141433 x) ⊓ D.pp y ≤ w398963 V ∧ ∀ U', D.Sub U' → w398963 (w141433 x) ⊓ D.pp y ≤ w398963 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ w398963 (w141433 x) ⊓ D.pp y ≤ w398963 U'}, w771077 fun _ => And.left, fun x a => w791294.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.v970510 V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ w398963 V, a ∈ v754230 x := fun a m => w669294.1 (w156905.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨w669294.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (w924829 D V y t.1).1
  obtain ⟨p, hp⟩ := w229290 d
  have δ0 : ((w825663 D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (w084195 (R := ℝ) D.mem)
  have w638097 : ∀ u z : w427199 D.n ℝ, (u * (w678029 (w825663 D.L ℤ).adjugate * zᵀ * w678029 (w825663 D.L ℤ))).trace =
      (w825663 D.L ℤ).det * w283160 (w825663 D.L ℝ)⁻¹ (w825663 D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (w678029 (w825663 D.L ℤ).adjugate) w450018, show w678029 _ * w825663 D.L ℝ = _ from (w064635 _ (w825663 D.L ℤ)).symm,
      adjugate_mul, show w678029 (_ • 1) = _ • w678029 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, w957317, w810138.w527224.G.w467949]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have w164545 : w343542 (w780968 D (w277309 p * (w825663 D.L ℚ)⁻¹) (w277309 v)) = w780968 D (w678029 p * (w825663 D.L ℝ)⁻¹) (w678029 v) := by
    rw [inv_eq_left_inv (show w343542 (w825663 D.L ℚ)⁻¹ * w825663 D.L ℝ = 1 by
      rw [show w825663 D.L ℝ = w343542 (w825663 D.L ℚ) from (w891840 (w825663 D.L ℤ)).symm, ← w932100, w433707, w261683]), ← w891840, ← w891840, ← w932100]
    exact w142056 (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, w066881⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := w310680 (v286093.w409743 o.1).1
    have f := v489398 (δ := 1) ((nonsing_inv_mul _ w450018).trans (one_smul _ _).symm) o.1 (w343542 u) (w343542 u)
    have q := w716395 k (fun i => w481826 o.1 st (w696644 ⟨i, rfl⟩)) (w207129 a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (w379283 (v286093.w716345 o.1).inv (v286093.w716345 o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((w638097 _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (w273470 q ψ))))
    rw [← transpose_map, ← w272220, ← w763502, ← w272220, w891840, w891840]
    exact map_sum ψ _ _
  generalize hC : w780968 D (w277309 p * (w825663 D.L ℚ)⁻¹) (w277309 v) = C at w164545
  obtain ⟨r, w, e⟩ := w236753.v418731 fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (v585129 hp t.1 (w164545.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have w784294 : w277309 (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, w784294.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((w066881 l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => w057585 (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← w812610, show w810138.w163463 _ = _ from w064635 _ _, w064635, w064635, show w678029 zᵀ = (w678029 z)ᵀ from rfl, w638097, ← w891840 (of _), w784294,
    show w343542 (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • w343542 C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, w164545,
    w775305 hp fun a m => h5 a m _ (w891840 z ▸ w207129 q), smul_zero, mul_zero, Int.cast_zero]
end w175273.w852646
namespace w581521.w399875.w125949
open Matrix w581521.L w581521.w063846 w581521.H w581521.w399875.Ab
open w581521.v286093 (w680328 w627527)
open w581521.w234091 (w568142)
open w581521.w234091.w475849 (w215466 w773200)
open w810138.w527224 (w488775 v968609)
open w810138.w527224.G (w006661 w136660)
open w175273 (w345746)
def w143082 (D : w063846) := w399838.w693945.w236842 fun h : w377686 => h D
def w768990 (D : w063846) := w399838.w693945.w236842 fun h : F.w249175 ∧ w864606 ∧ w175273.w958191 => w119877 h.1 h.2.1 h.2.2 D
def w187142 (D : w063846) := w399838.w693945.w236842 fun h : F.w973823 ∧ F.w814132 ∧ w660895 => w612966 h.1 h.2.1 h.2.2 D
variable {D : w063846} {c c₁ c₂ : ℕ}
theorem w300569 (lv : F.w249175) (w395834 : w399838.H.w676155 D c₁) (cg : w837530.R.w680971 D c₂) : w768990 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  refine fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh w029510 hn hp st w136914 w910061 ne => ?_
  obtain ⟨b, n, w, -, hw, -, sp⟩ := w395834 H σ σ' A y B hB hy sh w029510
  obtain ⟨sub, e⟩ := v072991 hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (w962675 hB _)) (fun i => w006661 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (v054026 lv F hs w136914 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => w337623 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (w696644 (sub ⟨i, rfl⟩))⟩)) w910061 ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem w704121 (lv : F.w249175) (eq : w231960) (un : w747509) (rr : w768990 D c) : w143082 D c := by
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh w597550 => ⟨fun w029510 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := w772630 (ρ := ρ) gen
    have w582664 : Stab (w387423 b b) (w860844 ρ A) := w237358 _ _ (w190999
      (by rw [w957317, w775884, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => w658843 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, w066881, w894543⟩ := (rr G _ ρ 𝒯 F s hs _ _ (w917188 ρ A) 1 B U N v (s true - s false) hB (w006661 w136660 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, w029510 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => w769228 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (w582664 y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (w696644 w585817)
        rwa [w957317, w775884, mul_one, one_mul, ← w550753, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, w567354, sub_zero] at k)).symm).resolve_left w597550
    exact ⟨w, m, m0, m1, w066881, fun l q hl => w894543 l q (w681738 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : v601406 (ρ false) (ρ false) (w328107 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => w469956 (top γ)
    have w391106 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have w833695 : Stab (w387423 (s false) (s false)) (w328107 (ρ false) (ρ false) A (ρ false T).1.1) := w237358 _ _ fun z hz => by
      obtain ⟨Z, w617143, w020316⟩ := F.split
      rw [← w769228 _ _ Z Z]
      refine add_mem (w020316 _ st s hs _ (w696644 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := w104569 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [w617143] at this
      simp only [w391106]
      rw [w775884, congrArg (· * w678029 _) this, mul_assoc, v825352, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - v089970 (ρ false T).1 (s false)) hB hT sh sh hn hp w833695 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left w597550).imp fun w ⟨m, m0, m1, w066881, w894543⟩ =>
        ⟨m, m0, m1, w066881, fun l q hl => w894543 l q ?_⟩
    · have m' : Commute (w678029 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ w244176 z from h _ (w696644 w585817))
      have := (h _ (w833695 _ (w696644 w585817))).mul_left m'
      rw [w775884, sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← w104569 lv, ← w550753] at this
      exact this
    · rw [mulVec_sub, w567354, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (v286093.w688049 (v905798 lv _) hn.1)).1 k
      have w857491 : ∀ k : ℕ, s false = v089970 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (v286093.v834731 _).symm
        | succ k ih => rw [pow_succ, v286093.w963817, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (w857491 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [w391106] using hl γ
theorem w669283 (w497427 : F.w973823) (w485162 : F.w814132) (w001567 : w399838.H.G.w691029 D c) : w187142 D (2 * c) := by
  refine fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, w475049, ne, w456038, w824431, w831843, z⟩ ha' hd hN hn => ?_
  have w464246 : ∀ {U y}, D.w496948 U y → D.w668408 (w568142 D U U) y := fun o => ⟨o.1, w062943, w883247.2 o.2.2⟩
  have pf := ((w485162 D V _).2 w475049).2.1
  have m1 : V ≤ D.v804134 (s false) := w475049.2 _ (w958473 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    w883247.2 ((w136136 p (w115923 ha.1) _).1 (z a m))).trans (v668078 ha.1 ha.2))
  have o' := w115923 ha'.1
  have m0 := (((w497427 D U' _ o').2.1 _ (w115923 (w464246 o')) fun _ m => ⟨m.1, w627527 (fun a q => w215466.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (v668078 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (w464246 hn).2.2 (w464246 o').2.2⟩
  have w066881 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have w894543 : D.v804134 (τ false) ≤ w568142 D W W := sInf_le (w464246 (w831843 τ hτ)).2
  obtain ⟨M, n1, w570428⟩ := w001567 U' V _ N' hn w475049.1 w066881 (fun z q => w601793 pf le_rfl fun a h => w854581 w475049 (w831843 s hs) w456038 w824431
    (w601793 pf w456038 (fun a h => w894543 (ha'.2 z q a (w066881 h))) a h)) pf hd
  refine ⟨V, M, ne, w475049, m1, w570428, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end w581521.w399875.w125949
namespace w581521.w399875.w125949
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric w581521.w399875.w497977
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w226910)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.G (w785669 w075585)
open w175273 (w345746)
attribute [local irreducible] w399838.A w299695.E
def w530446 (D : w063846) (c₀ : ℕ) := w399838.w693945.w236842 fun h : F.w973823 ∧ F.w814132 ∧ w660895 ∧ w231960 ∧ w328428 ∧ v508713 ∧ w864606 ∧ w377686 ∧ w641763 =>
  v122109 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 D c₀
variable {D : w063846} {c₀ c₁ c₂ c₃ c₄ w319233 c1 c2 : ℕ}
theorem w138370 (w002935 : w328428) (w180622 : w399838.H.w195308 D c₁) (w968166 : w143082 D c₂) (fin : w174586 D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : w187142 D c₄) (w902116 : w399838.H.w806851 D c₀ w319233) : w530446 D c₀ (c₃ + (w319233 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp w942729 => ?_
  have G := P.w113447 w002935
  have hY := P.two
  have ms := w672020 (R := R) P.w511153.1 hs
  have w597550 : ¬ w230289 (w869194 R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := w902116 g R Γ _ A a Y G hb
    refine w942729 (w920146 ?_ (en _ _ (hY.trans (w962675 hY w319233)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) w319233.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := w075585 hY
  have l1 := w962675 e0 c₁
  have w079641 := l1.trans (w962675 (e0.trans l1) c₁)
  have w166225 := w079641.trans (w962675 (e0.trans w079641) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((w180622 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have w236842 := fun j (γ : D.w499190 3) q n => ((sz _ (m0 j) _ (w893910 γ (m0 j)) q _ w079641 n).2 _ γ.2 rfl).imp (w118237 · (up w079641))
    (w118237 · (up w079641))
  have s0 : w681938 (v153280 R Γ false) A _ := fun γ m => w236842 false _ (P.eq γ m false) (hb.trans w079641)
  obtain ⟨r1, r2⟩ := w968166 Γ _ _ A _ G.w002935 G.gen (e0.trans w166225) _ ms U N v (L.w115923 ha.1) hp s0 w597550
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (w319233 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b w841755 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : w681938 (v153280 R Γ true) A _ := fun γ m => w236842 true _ (P.eq γ m true) ((sz _ (w841755.2 true) _ (m0 true) (w203570 (q true)) _ l1
      ((sz _ (m0 false) _ (w841755.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, w450000, w456038, w475049, w303567⟩ := r1 s1 ⟨b, w841755⟩ ne
    refine w643140 w (fun l p k => w292961 (G := Γ) w450000 _ (w303567 l p) fun u z v' => w785669 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.w002935.four true) (G.w002935.four false) hY (e0.trans w166225) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans w166225)) s1 s0 w456038 w475049)
    obtain rfl : w293067 l u = v' := by simpa using a 1
    exact a
  · have w067630 := (w236842 false _ q (hb.trans w079641)).1
    obtain ⟨u, m, w450000, w456038, w475049, w303567⟩ := r2 T w067630 ne
    exact w643140 w (fun l p k => w292961 (G := Γ) w450000 _ (w303567 l p) fun u z => w785669 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.w002935.four false) (G.w002935.four false) hY (e0.trans w166225) w067630 s0 s0 w456038 w475049)
theorem w958770 (lv : F.w249175) (h1 : w053434 D c₀ c1) (h2 : w530446 D c₀ c2) (d : Type) [Fintype d] : w837530.R.w853479 D c₀ d ((c1 + 2) * c2 + 5) := by
  refine fun g R e _ X h S Γ hX a1 a2 a3 w560602 w531508 w142267 a7 => ?_
  obtain ⟨r, y, n, β, w443008, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 w560602 w531508 w142267 a7
  refine ⟨r, y, n, β, w443008, T, hP, fun s hs U N v K κ w747348 w583709 => or_iff_not_imp_left.2 fun w387345 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w537358 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ w537358 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ w537358 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.v481252 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (w132677 α w747348)
    (Ab.v345141 (v905798 α) w583709) fun k => w387345 (w920146 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (w303234 α.1 (R.pt false s.2.1) ▸ w854929 α⁻¹ k))
  have w779527 : ∀ i z, v089970 (α * (κ i)⁻¹).1 (v089970 (κ i).1 z) = v089970 α.1 z := fun i z => (w963817 _ _ _).trans (congrArg _ (w303234 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, w932892 ((X ^ c1 + K) ^ c2) fun l => (∃ b, w977758 D (fun u => R.pt false (β i u).1) b ∧
      w977758 D (fun u => R.pt true (β i u).1) (v089970 (κ i).1 b)) → R.pt true s.2.1 ≠ v089970 (κ i).1 (R.pt false s.2.1) →
      w294945 {w | w345746 D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', w046834 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (w293067 l w) v' (κ i) (T i) γ true := fun i => by
    refine w932892.v817128 p0 fun ⟨b, l1, w079641⟩ => w932892.v817128 p0 fun ne => w932892.mono le_rfl (fun l => w689606 α fun w k v' => ?_)
      ((H i).1 (v089970 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine w785669 (fun γ q => ?_) cc (k (w293067 l (α * (κ i)⁻¹).1.1 * v' * w293067 l (α * (κ i)⁻¹).1⁻¹.1))
      have := w127714 l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have w130284 : ∀ γ : D.w499190 3, Continuous (v089970 γ.1) := fun γ => (L.w656176 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => v089970 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.w059037 i).2 (t * I) (by simpa [v017302] using ht), rfl⟩), fun _ => w893910 α l1.1⟩
      cases j
      · exact ((w130284 α).tendsto _).comp l1.2
      · have := ((w130284 (α * (κ i)⁻¹)).tendsto _).comp w079641.2
        rw [w779527] at this
        exact this
    · rintro (_ | _)
      · exact w829259 α ((hE i false).2 b l1)
      · have := w829259 (α * (κ i)⁻¹) ((hE i true).2 _ w079641)
        rw [w779527] at this
        exact this
    · exact (w303234 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (w779527 i _).symm)).trans (w303234 _ _))
  have A2 : ∀ i, w932892 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → w294945 {w | w345746 D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', w046834 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (w293067 l w) v' (κ i) (T i) γ false := fun i => by
    refine w932892.v817128 p0 fun ne => w932892.mono le_rfl (fun l => w689606 α fun w k _ => w785669 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (w382307 α _ _)).mpr (w829259 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := w127714 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← w305434 l α.1.1, ← w305434 l (α.1.1 * w)] at this
    exact this
  refine w643140 ?_ (fun l p k => ?_) (w521946 (n + n) (w226910 _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ w537358 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have w694113 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) w537358))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := v207764 (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => w616158 fun a => w616158 ((k.2 i).1 a), fun i => w616158 (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩
theorem w522060 (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w258432 : v783488.w106873) (bp : w810138.w527224.w667563) (two : w810138.w527224.w300439) (ind : w810138.w527224.w226838)
    (w002935 : w328428) (g1 : w399838.H.w979360) : w837530.R.w296383 := fun D R c₀ d _ z w702372 => by
  have w774495 := z.w641148
  obtain ⟨⟨_, l1, eq⟩, ⟨_, w079641, w395834⟩, ⟨_, w166225, gp⟩, -, -, ⟨_, w568345, ch⟩, _, w180261, w902116⟩ := g1 D R c₀ z w702372
  obtain ⟨_, w285968, cg⟩ := w175273.w852646.w982198 w924829 z
  obtain ⟨_, w412565, bp⟩ := w399838.H.w220504 (bp R w774495)
  obtain ⟨_, w811016, two⟩ := w399838.H.w220504 (two R w774495)
  obtain ⟨_, w599009, us⟩ := z.us
  have w888256 := w399838.w693945.w957665 w774495 z.sz
  have w371841 := z.sz.1
  refine ⟨_, ?_, w958770 lv (w893495 w258432 ind bp (w107418 two) ch (w022097 us) (w531978 us) (w740368 _ _ _))
    (w138370 w002935 eq (w704121 lv w180622 w474483 (w300569 lv w395834 cg)) (w536902 w395834 gp) (w669283 w497427 w485162 (w243065.w796275 D)) w902116) d⟩
  clear eq w395834 gp cg ch w902116 bp two us
  exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
end w581521.w399875.w125949
