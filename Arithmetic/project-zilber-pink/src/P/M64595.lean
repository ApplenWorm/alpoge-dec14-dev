import P.M48103
import P.M65852
import P.M10160
import P.M23200

set_option autoImplicit false
noncomputable section
namespace w175273.w852646
open Matrix w581521 w581521.L w581521.w234091 w581521.w399875 w581521.w399875.Ab w581521.w234091.w006108
open w810138.w527224 (w488775 w385141)
open w810138.w527224.G (w006661 w267958 w083196 w292773 w021302 w379283 w283160)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {D : w063846}

theorem v015178 (κ : Type) [Fintype κ] : ∃ c : ℕ, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  obtain ⟨c, hc⟩ := w021302 (Fintype.card κ).factorial (Fintype.card κ)
  refine ⟨c, fun S X hX b h => ?_⟩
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
theorem w801749 {R : Type} [CommRing R] (x s : w427199 n R) :
    (x * s).trace = (fun k : Fin n × Fin n => s k.2 k.1) ⬝ᵥ fun k => x k.1 k.2 := by
  simp [trace, mul_apply, dotProduct, Fintype.sum_prod_type, mul_comm]
theorem w918628 {R : Type} [CommRing R] (u x : w427199 n R) (a b : Fin n) :
    (u * (single a b 1 * x - x * single a b 1)).trace = (x * u - u * x) b a := by
  rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← trace_sub, ← sub_mul, trace_mul_single]
  simp
theorem w418333 (a b : w427199 n ℤ) : w277309 (a * b) = w277309 a * w277309 b := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w502884 (W K : w427199 n ℤ) : ∃ c : ℕ, ∀ (τ : Type) (x : τ → w427199 n ℤ) (B : ℝ), 2 ≤ B → (∀ i, w488775 B (x i)) →
    (∀ u : w427199 n ℚ, (∀ i, Commute (w277309 (x i)) u) → (∀ z, (∀ i, Commute (w277309 (x i)) z) → (u * (w277309 W * zᵀ * w277309 K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : w427199 n ℤ), (∀ z, (∀ i, Commute (w277309 (x i)) (w277309 z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, w385141 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  obtain ⟨c, hc⟩ := v015178 (Fin n × Fin n)
  obtain ⟨c₁, H⟩ := w230523.Z.w617143 (Fin n)
  obtain ⟨a, ha⟩ := w021302 (2 * Fintype.card (Fin n)) 1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖W p.1 p.2‖ ‖K p.1 p.2‖
  obtain ⟨k, hk⟩ := w021302 (Fintype.card (Fin n) * Fintype.card (Fin n) * C * C) ((a + 2) * c₁)
  refine ⟨(k + a + 1) * c, fun τ x B hB hx nd => ?_⟩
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

section
variable {R : Type} [CommRing R]
variable (D) in
def w780968 (S v : w427199 D.n R) : w427199 D.n R := ∑ i, ∑ j, S i j • ⁅ad D.L R (Pi.single i 1), ⁅ad D.L R (Pi.single j 1), v⁆⁆
theorem w849755 (P Q v : w427199 D.n R) : w780968 D (P * Qᵀ) v = ∑ k, ⁅ad D.L R (Pᵀ k), ⁅ad D.L R (Qᵀ k), v⁆⁆ := by
  have e : ∀ a : w295602 D.n R, ad D.L R a = ∑ i, a i • ad D.L R (Pi.single i 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a, w963047]
    simp only [w758509]
  simp only [w780968, e (Pᵀ _), e (Qᵀ _), sum_lie, lie_sum, smul_lie, lie_smul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    transpose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
  simp only [mul_comm]
theorem w534063 (c : R) (S v : w427199 D.n R) : w780968 D (c • S) v = c • w780968 D S v := by
  simp only [w780968, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
theorem w142056 {S : Type} [CommRing S] (f : R →+* S) (P v : w427199 D.n R) : (w780968 D P v).map f = w780968 D (P.map f) (v.map f) := by
  have e : ∀ (R : Type) [CommRing R] i, ad D.L R (Pi.single i 1) = (D.L.c i).map Int.cast := fun R _ i => by
    rw [w945512, w447472, Fintype.linearCombination_apply_single, one_smul]
  ext a b
  simp [w780968, Ring.lie_def, e, Matrix.sum_apply, mul_apply]
theorem w842269 (g P : w427199 n R) (k : Fin n) : (g * P)ᵀ k = g *ᵥ Pᵀ k := rfl
theorem w444570 {g g' K : w427199 D.n R} (h : w954675 D.L g) (e : g * g' = 1) (k : K * w825663 D.L R = 1) (P v : w427199 D.n R) :
    w780968 D (g * P * g' * K) (g * v * g') = g * w780968 D (P * K) v * g' := by
  have e' := mul_eq_one_comm.1 e
  have a : g' * K = K * gᵀ := by
    rw [← one_mul (g' * K), ← k, ← h.w825663 e, ← mul_one (K * gᵀ), ← mul_eq_one_comm.1 k]
    simp only [mul_assoc, ← mul_assoc g g', e, one_mul]
  have b : ∀ A B : w427199 D.n R, ⁅g * A * g', g * B * g'⁆ = g * ⁅A, B⁆ * g' := fun A B => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g' g, e', one_mul]
  rw [mul_assoc _ g', a, ← mul_assoc, mul_assoc g P, ← mul_one g, w849755, mul_one, ← mul_one (P * K), ← transpose_one, w849755,
    transpose_one, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [w842269, h.w819044 e, ← b, ← b, ← h.w819044 e ((1 : w427199 D.n R) i), ← transpose_one, ← w842269, mul_one]
end
theorem w433707 : (w825663 D.L ℚ)⁻¹ * w825663 D.L ℚ = 1 := nonsing_inv_mul _ (w084195 D.mem).isUnit

theorem w643520 (m0 : v132643) (w450000 : K) (w800691 : w706953) : w840362 := by
  rintro D C s v w h ⟨V, N, p, q, t, hp, e⟩ σ u m
  obtain ⟨u', wf, -⟩ := (m0 D (w964141 C) σ s s u m).1
  obtain ⟨p', hp', c⟩ := ((w450000 D u u' wf V V (w800691 D C σ s u V m t)).2.2.2.2 le_rfl).2 N p N hp ⟨hp.1, fun a => ⟨_, hp.2 a⟩⟩
  have : w277309 p' = w277309 p := mulVec_injective (funext fun x => sub_eq_zero.1 (w997667 hp ⟨sub_mem ((w571171.1 hp').2 x).1
    ((w571171.1 hp).2 x).1, by
      have := sub_mem ((w571171.1 hp).2 x).2 ((w571171.1 hp').2 x).2
      rwa [sub_mulVec, sub_mulVec, sub_sub_sub_cancel_left] at this⟩))
  have c := (w660785 wf.c wf.c).1 c
  have k := w444570 wf.h wf.i (K := w693447 (w825663 D.L ℚ)⁻¹) (by rw [w549512, ← w700150, w433707, w035830]) (w693447 (w277309 p)) (w693447 (w277309 v))
  rw [c, this, (w660785 wf.c wf.c).1 (h σ u m), mul_assoc _ _ (v080706 u'), mul_assoc _ _ (v080706 u'), wf.i, mul_one, mul_one, ← w700150,
    ← show w693447 _ = w780968 D (w693447 _) (w693447 _) from w142056 (algebraMap ℚ w691908) _ _] at k
  rw [w660785 wf.c wf.c, show w277309 w = q • w780968 D _ _ from e, map_smul, mul_smul_comm, smul_mul_assoc]
  conv_rhs => rw [k, mul_assoc, wf.symm.i, mul_one]

theorem w886644 {K A A' : w427199 n ℝ} (k : IsUnit K.det) (h : Aᵀ * K = -(K * A')) (u v : w427199 n ℝ) :
    w283160 K⁻¹ K ⁅A', u⁆ v = -w283160 K⁻¹ K u ⁅A, v⁆ := by
  have h' : K⁻¹ * Aᵀ = -(A' * K⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right K Aᵀ k, h, neg_mul, mul_neg, mul_assoc K, nonsing_inv_mul_cancel_left _ _ k]
  have := trace_mul_comm A' (u * K⁻¹ * vᵀ * K)
  rw [← sub_eq_zero, ← trace_sub] at this
  rw [eq_neg_iff_add_eq_zero, w810138.w527224.G.w467949, w810138.w527224.G.w467949, ← trace_add, ← this, Ring.lie_def, Ring.lie_def, transpose_sub,
    transpose_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) u * K⁻¹ * vᵀ * h - u * h' * vᵀ * K
section
variable {V : w508236 D.n} {y y' : w295602 D.n ℝ} {N : ℕ} {p : w427199 D.n ℤ} (hp : D.v547096 V N p) {v z : w427199 D.n ℝ}
include hp
theorem w775305 (h : ∀ a ∈ w398963 V, w387423 a a z = 0) : w283160 (w825663 D.L ℝ)⁻¹ (w825663 D.L ℝ) (w780968 D (w678029 p * (w825663 D.L ℝ)⁻¹) v) z = 0 := by
  rw [← mul_one (w678029 p * _), ← transpose_one, w849755, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [w886644 w450018 (w003932 _), w842269, show ⁅_, z⁆ = 0 from h _ (v527400 hp _), map_zero, neg_zero]
theorem v585129 (o : D.w496948 V y) (h : w780968 D (w678029 p * (w825663 D.L ℝ)⁻¹) v = 0) : ∀ a ∈ w398963 V, w387423 a a v = 0 := by
  have M := v286093.w716345 o.1
  have k := (v286093.w409743 o.1).1
  have mu := M.det_pos.ne'.isUnit
  obtain ⟨B, eB⟩ : ∃ B : w427199 D.n ℝ, B * Bᵀ = (D.w569409 y)⁻¹ := ⟨CFC.sqrt _, (congrArg _ (CFC.sqrt_nonneg _).posSemidef.1).trans
    (CFC.sqrt_mul_sqrt_self _ M.inv.posSemidef.nonneg)⟩
  have c0 : Commute (ad D.L ℝ y) (w678029 p) := sub_eq_zero.1 ((w136136 hp o y).2 o.2.2)
  have c1 : w178655 D.L y * w678029 p = w678029 p * w178655 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  have e : w678029 p * B * (w678029 p * B)ᵀ = (N : ℝ) • (w678029 p * (D.w569409 y)⁻¹) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc B, eB, ← mul_nonsing_inv_cancel_right _ (w678029 p)ᵀ mu, show (w678029 p)ᵀ * _ = _ * w678029 p from w182631 hp o,
      mul_assoc (D.w569409 y), nonsing_inv_mul_cancel_left _ _ mu, ← mul_assoc, show w678029 p * w678029 p = _ • w678029 p from w837989 hp o, smul_mul_assoc]
  have s := w849755 (w178655 D.L y * (w678029 p * B)) (w678029 p * B) v
  rw [mul_assoc, e, w401940 o.1, mul_smul_comm, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, c1, mul_assoc _ _ (w178655 D.L y), w310680 k, mul_one,
    smul_neg, ← neg_smul, w534063, h, smul_zero] at s
  have s := congrArg (w283160 (D.w569409 y)⁻¹ (D.w569409 y) · v) s
  have j : ∀ b, (ad D.L ℝ b)ᵀ * D.w569409 y = -(D.w569409 y * ad D.L ℝ (w178655 D.L y *ᵥ b)) := fun b => by
    rw [(w582246 k).w819044 (w310680 k), show D.w569409 y = -(w825663 D.L ℝ * w178655 D.L y) from rfl, mul_neg, ← mul_assoc, w003932]
    simp only [neg_mul, mul_assoc, ← mul_assoc (w178655 D.L y) (w178655 D.L y), w310680 k, one_mul]
  simp only [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, w842269 (w178655 D.L y), w886644 mu (j _), Finset.sum_neg_distrib,
    zero_eq_neg] at s
  have t : ∀ i, ⁅ad D.L ℝ ((w678029 p * B)ᵀ i), v⁆ = 0 := fun i => by_contra fun q => (w379283 M.inv M q).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (eq_or_ne ⁅ad D.L ℝ ((w678029 p * B)ᵀ i), v⁆ 0).elim
      (fun z => by rw [z]; simp) fun z => (w379283 M.inv M z).le).1 s i (Finset.mem_univ i))
  intro a m
  have : ((N : ℝ) * N) • a = ∑ i, ((w678029 p * B)ᵀ *ᵥ (D.w569409 y *ᵥ a)) i • (w678029 p * B)ᵀ i := by
    rw [mul_smul, ← w042049 hp o m, ← smul_mulVec, show w810138.w163463 p = w678029 p from rfl, ← nonsing_inv_mul_cancel_right _ (w678029 p) mu, ← smul_mul_assoc,
      ← e, nonsing_inv_mul_cancel_right _ _ mu, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]
  have := congrArg (fun b => ⁅ad D.L ℝ b, v⁆) this
  simp only [w963047, w758509, sum_lie, smul_lie, t, smul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 (v918797 hp).ne')
theorem w002906 (w924829 : F.w311857) {A : w508236 D.n} (o : D.w496948 A y) (o' : D.w496948 A y') (t : D.v970510 V y) (le : V ≤ A)
    (h : w398963 A ⊓ D.pp y ≤ w398963 V) : w398963 A ⊓ D.pp y' ≤ w398963 V := by
  have k := (v286093.w409743 o.1).1
  have le' := w156905.2 le
  have id : V ≤ V ⊓ w568142 D A V := t.2 _ (fun u a w b => ⟨t.1.2.1 u a.1 w b.1, w475849.w215466.2 fun x c => by
      rw [v511422]
      exact add_mem (t.1.2.1 _ (w475849.w215466.1 a.2 x c) w b.1) (t.1.2.1 u a.1 _ (w475849.w215466.1 b.2 x c))⟩) (by
    rintro _ ⟨a, c, rfl⟩
    refine w442435.ge ⟨a, w990276.2 fun φ => w475849.w215466.2 fun x m => ?_⟩
    have w066881 := v286093.w807714 o (o.2.2 x m)
    have z : ad D.L ℝ y *ᵥ (w729349 x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w729349 x) = 0 := by
      rw [mulVec_add, w769347 (x := ad D.L ℝ y *ᵥ w729349 x) o.1 ⟨_, rfl⟩, add_neg_cancel]
    rw [← w717446, ← w691207, ← add_sub_cancel_right (w729349 x) (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w729349 x), w550753, sub_mulVec]
    refine w990276.1 (sub_mem (h ⟨w383338 o.2.1 _ (add_mem (w663332 m) w066881) _ (le' a), _, (v511422 _ (w729349 x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w729349 x) c).trans ?_⟩)
      (w383338 t.1.2.1 _ (h ⟨w066881, _, rfl⟩) _ a)) φ
    rw [z, w611040, zero_mulVec, zero_add]; rfl)
  obtain ⟨a, a1, a2⟩ := (w924829 D A y' o').2.2.1
  have w733006 : ∀ b ∈ w398963 V, ad D.L ℝ y' *ᵥ b ∈ w398963 V := fun b m => by
    have := w796401.1 a2 b (le' m)
    rw [w605519, neg_eq_zero, w550753, sub_mulVec, sub_eq_zero] at this
    exact this ▸ w359305 (fun x c w d => w663332 (w475849.w215466.1 (id d).2 x c)) a a1 b m
  rintro b ⟨m, q⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ad D.L ℝ y' *ᵥ ((N : ℝ) • ad D.L ℝ y' *ᵥ b - w678029 p *ᵥ ad D.L ℝ y' *ᵥ b) := ⟨_, rfl⟩
  have w247127 : w ∈ w398963 A := hw ▸ v286093.w807714 o' (sub_mem (Submodule.smul_mem _ _ (v286093.w807714 o' m)) (le' (v527400 hp _)))
  have w187560 : ad D.L ℝ y *ᵥ w = 0 := v253188 t.1 (h ⟨v286093.w807714 o w247127, _, rfl⟩) fun z c => by
    rw [w519622, hw, w519622, sub_dotProduct, smul_dotProduct, show (w678029 p *ᵥ _) ⬝ᵥ _ = _ from v638756 hp _ (w733006 _ (v286093.w807714 t.1 c)),
      smul_eq_mul, sub_self, neg_zero, neg_zero]
  have w850106 : w = 0 := by_contra fun z => by
    have u := (v286093.w716345 o.1).dotProduct_mulVec_pos z
    have u' := (v286093.w716345 o'.1).dotProduct_mulVec_pos z
    rw [star_trivial, v286093.w928618, w178655, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec] at u u'
    rw [w187560, mulVec_zero, smul_zero, add_zero] at u
    rw [w769347 o'.1 ⟨_, hw.symm⟩, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at u'
    linarith
  rw [w850106, mulVec_sub, mulVec_smul, w769347 o'.1 q, eq_comm, sub_eq_zero] at hw
  exact neg_mem_iff.1 (((w398963 V).smul_mem_iff (v918797 hp).ne').1 (hw ▸ w733006 _ (v527400 hp _)))
end

theorem w272220 (φ : ℝ →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (z : w427199 n ℝ) : (w343542 A * z).map φ = A * z.map φ :=
  Matrix.ext fun i j => congrFun (w717446 φ A (zᵀ j)) i
theorem w763502 (φ : ℝ →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (z : w427199 n ℝ) : (z * w343542 A).map φ = z.map φ * A := transpose_injective (by
  rw [← transpose_map, transpose_mul, transpose_mul]
  exact w272220 φ Aᵀ zᵀ)
theorem w891840 (A : w427199 n ℤ) : w343542 (w277309 A) = w678029 A := Matrix.ext fun _ _ => Rat.cast_intCast _
variable {τ : Type} {x : τ → w427199 D.n ℤ} {y a : w295602 D.n ℝ} {z : w427199 D.n ℝ}
theorem w273470 (h : ∀ i, Commute (w678029 (x i)) z) (φ : ℝ →ₗ[ℚ] ℚ) (i : τ) : Commute (w277309 (x i)) (z.map φ) := by
  rw [Commute, SemiconjBy, ← w272220, ← w763502, w891840, (h i).eq]
theorem w207129 {u : w427199 D.n ℚ} (h : ∀ i, Commute (w277309 (x i)) u) (i : τ) : Commute (w678029 (x i)) (w343542 u) := by
  rw [Commute, SemiconjBy, ← w891840, ← w932100, ← w932100, (h i).eq]
theorem w549740 (h : ∀ i, Commute (w678029 (x i)) z) : ∀ u ∈ w869456 (Set.range x), u * z = z * u := fun u m => sub_eq_zero.1
  (w237358 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (h i).eq) u m)
theorem w716395 {g g' : w427199 D.n ℝ} (e : g' * g = 1) (s : ∀ i, g * w678029 (x i) * g' ∈ w869456 (Set.range x)) (h : ∀ i, Commute (w678029 (x i)) z) (i : τ) :
    Commute (w678029 (x i)) (g' * z * g) := by
  have := congrArg (g' * · * g) (w549740 h _ (s i))
  simpa only [Commute, SemiconjBy, mul_assoc, ← mul_assoc g' g, e, one_mul, mul_one] using this
variable (x) in
def v754230 : Submodule ℝ (w295602 D.n ℝ) where
  carrier := {a | ∀ z, (∀ i, Commute (w678029 (x i)) z) → ⁅ad D.L ℝ a, z⁆ = 0}
  zero_mem' z _ := by rw [w611040, zero_lie]
  add_mem' u v z h := by rw [w512220, add_lie, u z h, v z h, add_zero]
  smul_mem' c _ u z h := by rw [w758509, smul_lie, u z h, smul_zero]
variable (x) in
def w141433 : w508236 D.n := ((v754230 x).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)
theorem w669294 : a ∈ w398963 (w141433 x) ↔ a ∈ v754230 x := ⟨fun h => w934931.2 (fun _ h => h) h, fun h => w990276.2 fun φ z c =>
  Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => by
    have e : ad D.L ℚ (φ ∘ a) = (ad D.L ℝ a).map φ := Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h _ (w207129 (w273470 c ψ))))
    simp only [w272220, w763502, ← e] at this
    change (ad D.L ℝ (w729349 (φ ∘ a)) * z - z * ad D.L ℝ (w729349 (φ ∘ a))).map ψ i j = 0
    rw [Matrix.map_sub _ ψ.map_sub, w691207, w272220, w763502, this, sub_self, Matrix.zero_apply]⟩
theorem w366203 (s : ∀ z, (∀ i, Commute (w678029 (x i)) z) → ∀ i, Commute (w678029 (x i)) ⁅ad D.L ℝ y, z⁆) (h : a ∈ v754230 x) : ad D.L ℝ y *ᵥ a ∈ v754230 x :=
  fun z c => by rw [w343292, ← Ring.lie_def, lie_lie, h z c, h _ (s z c), lie_zero, sub_self]
theorem w112434 (m : y ∈ D.X) (st : Stab (w387423 y y) (Set.range x)) : D.w496948 (w141433 x) y :=
  ⟨m, fun u h w k => show w729349 _ ∈ v754230 x from w412362 u w ▸ w366203 (fun z c i => (show ⁅ad D.L ℝ (w729349 u), z⁆ = 0 from h z c) ▸ Commute.zero_right _) k,
    fun u h => w669294.2 (w366203 (fun z c i => by
      have e := w549740 c _ (st _ (w696644 ⟨i, rfl⟩))
      have f := (c i).eq
      rw [w775884] at e
      rw [Commute, SemiconjBy, Ring.lie_def]
      linear_combination (norm := noncomm_ring) -e + ad D.L ℝ y * f - f * ad D.L ℝ y) h)⟩

theorem w010924 (w924829 : F.w311857) : w958191 := fun D => by
  obtain ⟨c, hc⟩ := w502884 (w825663 D.L ℤ).adjugate (w825663 D.L ℤ)
  refine ⟨c, fun U y N v n x B o _ hB hx st => ?_⟩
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

theorem w808626 (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) : w538807 := fun D y γ m => by
  have g := (((lv D 3).1 γ).1 m).1
  have tt : ∀ V, D.v970510 V y → D.v970510 (V.map (w430843 γ).mulVecLin) (v089970 γ y) := fun V t =>
    v286093.w555126 γ ▸ (w599009 D D _ V y ((lv D 1).2 γ g) t.1).2.2.2.2 t
  have eq : ∀ V : w508236 D.n, V.map (w430843 γ).mulVecLin ≤ V → V.map (w430843 γ).mulVecLin = V := fun V h => Submodule.eq_of_le_of_finrank_eq h
    (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (w619373 γ).1)) V).finrank_eq.symm
  refine ⟨fun n x V t st h s => eq V ?_, ?_⟩
  · have o := w112434 t.1.1 st
    have le : V ≤ w141433 x := t.2 _ o.2.1 fun a k => w669294.2 ((h a k.2).1 k.1)
    have e := eq (w141433 x) (by
      rintro _ ⟨a, k, rfl⟩ z c
      have := congrArg (w656176 ℝ γ * · * w656176 ℝ γ⁻¹) (show ⁅ad D.L ℝ (w729349 a), w656176 ℝ γ⁻¹ * z * w656176 ℝ γ⁆ = 0 from k _ (w716395 (w619373 γ).2 (fun i => by
        have := s i
        rwa [w064635, w064635] at this) c))
      change ⁅ad D.L ℝ (w729349 (w430843 γ *ᵥ a)), z⁆ = 0
      rw [w236753.w763356, show v089970 γ (w729349 a) = w656176 ℝ γ *ᵥ w729349 a from rfl, w954675.w819044 (w787498 g) (w619373 γ).1]
      simpa only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc (w656176 ℝ γ) (w656176 ℝ γ⁻¹), (w619373 γ).1, one_mul, mul_one, mul_zero,
        zero_mul] using this)
    obtain ⟨N, d⟩ := (w924829 D V y t.1).1
    obtain ⟨p, hp⟩ := w229290 d
    exact (tt V t).2 V t.1.2.1 ((inf_le_inf_right _ (w156905.2 ((Submodule.map_mono le).trans e.le))).trans
      (w002906 hp w924829 o (e ▸ (v286093.v159054 lv w599009 g o).1) t le fun a k => (h a k.2).2 (w669294.1 k.1)))
  · rintro v w ⟨V, N, p, q, t, hp, e⟩
    refine ⟨_, N, _, q, tt V t, v345141 g hp, show w277309 _ = q • w780968 D (w277309 _ * _) (w277309 _) from ?_⟩
    simp only [w418333]
    rw [w444570 (w787498 g) (w619373 γ).1 w433707, show w277309 w = q • w780968 D _ _ from e, mul_smul_comm, smul_mul_assoc]
end w175273.w852646
