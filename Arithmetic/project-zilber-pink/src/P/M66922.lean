import P.M90463
import P.M98117
import P.M72776

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w806956
open Matrix w581521.w380013 w581521.w380013.w990750 w581521.w380013.w559729 Ideal.Quotient
section
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B] {τ : A →+* B} {x y x' y' : w295602 n A}
theorem w947723 (h : τ ∘ x = τ ∘ y) (k : τ ∘ x' = τ ∘ y') : τ ∘ (x + x') = τ ∘ (y + y') := funext fun i =>
  (map_add τ _ _).trans ((congrArg₂ _ (congrFun h i) (congrFun k i)).trans (map_add τ _ _).symm)
theorem w059286 (h : τ ∘ x = τ ∘ y) : τ ∘ (-x) = τ ∘ (-y) := funext fun i =>
  (map_neg τ _).trans ((congrArg _ (congrFun h i)).trans (map_neg τ _).symm)
theorem w690420 (M : w427199 n A) (h : τ ∘ x = τ ∘ y) : τ ∘ (M *ᵥ x) = τ ∘ (M *ᵥ y) := by rw [← w045393, ← w045393, h]
theorem w165006 {I : Ideal A} : mk I ∘ x = mk I ∘ y ↔ ∀ i, x i - y i ∈ I := funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq)
open Polynomial in
theorem w317477 {g M : w427199 n A} {N : ℕ} (h : (g - 1) ^ N = (p : A) • M) (i : ℕ) : ∃ M', g ^ p ^ (i + N * (i + 1)) = 1 + (p : A) ^ (i + 1) • M' := by
  have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one (I := Ideal.span {(p : A[X])} ⊔ Ideal.span {X}) (x := X + 1) (y := 1)
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) (SModEq.sub_mem.2 (Ideal.mem_sup_right (by
      rw [add_sub_cancel_right]; exact Ideal.mem_span_singleton_self _))) (i + N * (i + 1)))
  rw [add_right_comm] at this
  obtain ⟨a, a1, b, w747348, e⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow this)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at a1 w747348
  obtain ⟨a, rfl⟩ := a1
  obtain ⟨b, rfl⟩ := w747348
  have := congrArg (aeval (g - 1)) e
  simp only [map_add, map_mul, map_pow, map_sub, map_one, aeval_X, map_natCast, sub_add_cancel, one_pow] at this
  exact ⟨aeval (g - 1) a + M ^ (i + 1) * aeval (g - 1) b, by
    rw [← sub_eq_iff_eq_add', ← this, pow_mul, h, _root_.smul_pow, smul_add, smul_mul_assoc, ← Nat.cast_pow, ← Nat.cast_pow,
      ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul A _ (aeval (g - 1) a)]⟩
theorem w314679 {K v g g' : w427199 n A} (u : IsUnit K.det) (h : vᵀ * K = K * v) (k : gᵀ * K = K * g') (i : g' * g = 1) (s : v * v = v)
    (e : v * g * v = g * v) : g * v * g' = v := by
  have e' : v * g' * v = v * g' := by
    have := congrArg (fun X : w427199 n A => K⁻¹ * (Xᵀ * K)) e
    simp only [transpose_mul, mul_assoc, h, k] at this
    rwa [← mul_assoc gᵀ, k, mul_assoc K, ← mul_assoc vᵀ, ← mul_assoc vᵀ, h, mul_assoc K, mul_assoc K, nonsing_inv_mul_cancel_left _ _ u,
      nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc] at this
  have := mul_eq_one_comm.1 (show (v * g' + (1 - v)) * (g * v + (1 - v)) = 1 by
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, e, e', s, mul_assoc v g' g, i]; abel)
  simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, mul_assoc g v v, s] at this
  linear_combination (norm := abel) this
end

variable {p : ℕ} {e : Loc p} (v : w590302 p e.w.V) {π : e.w.V} {Λ : w476069.v574918 e.l}
theorem o097893 {ι : Type} [Finite ι] {f : ι → e.w.V} {r : ℝ} (w575353 : 0 ≤ r) (h : ∀ i, e.v.ν (f i) ≤ r) : ∃ t : e.w.V, e.v.ν t ≤ r ∧ ∀ i, t ∣ f i :=
  let ⟨t, a, _, b⟩ := w382937 0 f; ⟨t, a.elim (fun u => u ▸ (map_zero e.v.ν).trans_le w575353) fun ⟨i, u⟩ => u ▸ h i, b⟩
variable (e) in
def v602423 {A : Type} [CommRing A] (w : Fin e.s.m → A) : w295602 e.s.N A := ∑ k, w k • Pi.single (e.s.low k).1 1
section
variable {A : Type} [CommRing A] {w : Fin e.s.m → A} {W : w295602 e.s.N A}
theorem w422725 {i} : e.H.wt i ⬝ᵥ e.μ = -1 ↔ e.s.w i = 0 := by
  have := e.hH.2.2 i
  rw [Fin.ext_iff]
  change _ ↔ _ = 0
  omega
theorem w157924 (k) : v602423 e w (e.s.low k).1 = w k := by simp [v602423, Pi.single_apply, Subtype.val_inj]
theorem w834083 (h : ∀ k, w k ≠ 0 → e.H.wt (e.s.low k).1 ∈ Λ) : w135607 e.H e.μ Λ (v602423 e w) := fun i u => by
  obtain ⟨k, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply _ _ _).symm.trans_ne u)
  obtain rfl : i = (e.s.low k).1 := by_contra fun n => z (by simp [n])
  exact ⟨w422725.2 (e.s.low k).2, h k (left_ne_zero_of_mul z)⟩
theorem w055876 (P : Fin e.s.N → Prop) (h : ∀ k, P (e.s.low k).1) (h' : ∀ i, e.H.wt i ⬝ᵥ e.μ ≠ -1 → P i) (i) : P i :=
  (em _).elim (fun u => by have := h (e.s.low.symm ⟨i, w422725.1 u⟩); rwa [Equiv.apply_symm_apply] at this) (h' i)
theorem w352259 (h : w135607 e.H e.μ Λ W) (u : ∀ k, w k = W (e.s.low k).1) : v602423 e w = W := funext (w055876 _ (fun k => (w157924 k).trans (u k))
  fun i n => (by_contra fun z => n (w834083 (Λ := ⊤) (fun _ _ => trivial) i z).1 : v602423 e w i = 0).trans
    (by_contra fun z => n (h i (Ne.symm z)).1))
theorem w096061 {t : A} {w' : Fin e.s.m → A} (h : ∀ k, t ∣ w k - w' k) (i) : t ∣ v602423 e w i - v602423 e w' i := by
  rw [v602423, v602423, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => (sub_mul (w k) _ _ ▸ (h k).mul_right _ :)
end

include v
theorem w333840 {n : ℕ} (d : (p : e.w.V) ∣ π) (T : w295602 n e.w.V → w295602 n e.w.V → w295602 n e.w.V)
    (h : ∀ (I : Ideal e.w.V) u u' z z', mk I ∘ u = mk I ∘ u' → mk I ∘ z = mk I ∘ z' → mk I ∘ T u z = mk I ∘ T u' z') :
    ∃ s : w295602 n e.w.V → w295602 n e.w.V, (∀ z u, z + π • T u z = u ↔ u = s z) ∧
      ∀ t z z', (∀ i, t ∣ z i - z' i) → ∀ i, π * t ∣ (s z - z - (s z' - z')) i := by
  have := v.2
  have m := Ideal.mem_span_singleton.2 d
  choose s s1 s2 using fun z => v062926 (Ideal.span {(p : e.w.V)}) (fun u => z + π • T u z) fun k u u' c i => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, Pi.smul_apply, Pi.smul_apply, ← smul_sub]
    exact w442963.w657277 m (w165006.1 (h _ u u' z z (w165006.2 c) rfl) i)
  refine ⟨s, fun z u => ⟨s2 z u, fun q => q ▸ s1 z⟩, fun t z z' c => ?_⟩
  obtain ⟨δ, d1, d2, d3⟩ := w382937 t (s z - s z')
  have q : ∀ i, π * δ ∣ (s z - z - (s z' - z')) i := fun i => by
    rw [sub_eq_iff_eq_add'.2 (s1 z).symm, sub_eq_iff_eq_add'.2 (s1 z').symm, ← smul_sub]
    exact mul_dvd_mul_left π (Ideal.mem_span_singleton.1 (w165006.1 (h _ _ _ _ _ (w165006.2 fun i => Ideal.mem_span_singleton.2 (d3 i))
      (w165006.2 fun i => Ideal.mem_span_singleton.2 (d2.trans (c i)))) i))
  refine fun i => (mul_dvd_mul_left π (d1.elim (fun u => u.symm.dvd) fun ⟨i, u⟩ => ?_)).trans (q i)
  obtain ⟨b, hb⟩ := q i
  refine (w424399 this (z := 1 - π * b) (by rw [sub_sub_cancel_left]; exact neg_mem (Ideal.mul_mem_right _ _ m))).dvd_mul_right.1 ?_
  convert c i using 1
  simp only [Pi.sub_apply] at hb u
  linear_combination hb + u
theorem v076777 (γ : w161820 e.H e.μ e.w.V) (d : (p : e.w.V) ∣ π) {M : w427199 e.s.N e.w.V} (a : w231902 e.H ⊤ (1 + π • M)) (Λ : w476069.v574918 e.l) :
    ∃ ζ ω : w295602 e.s.N e.w.V → w295602 e.s.N e.w.V, ∀ z, w135607 e.H e.μ Λ z → w135607 e.H e.μ Λ (ζ z) ∧ w135607 e.H e.μ ⊤ (ω z) ∧
      w925180 e.H e.μ (ex e.H (-ω z) * (1 + π • M) * ex e.H (ζ z)) ∧
      (∀ i, (e.H.wt i ∈ Λ → ω z i = z i) ∧ π ∣ (ω z - z) i ∧ π ∣ (ζ z - z) i) ∧ ∀ t z', w135607 e.H e.μ Λ z' →
        ((∀ i, t ∣ z i - z' i) → ∀ i, π * t ∣ (ω z - z - (ω z' - z')) i) ∧
        ((∀ i, t ∣ z' i - ζ z i) → ∃ y, w135607 e.H e.μ Λ y ∧ ζ y = z' ∧ ∀ i, t ∣ y i - z i) := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : _ → _ → _, ∀ Z W, Ψ Z W = v139598 e.H e.μ _ *ᵥ ex e.H (-W) *ᵥ M *ᵥ (γ.h + Z) := ⟨_, fun _ _ => rfl⟩
  have w856394 : ∀ (I : Ideal e.w.V) Z Z' W W', mk I ∘ Z = mk I ∘ Z' → mk I ∘ W = mk I ∘ W' → mk I ∘ Ψ Z W = mk I ∘ Ψ Z' W' :=
    fun I Z Z' W W' h k => by
      rw [hΨ, hΨ]
      refine w690420 _ ?_
      rw [← w045393 _ (ex _ _), ← w045393 _ (ex _ _), γ.w477719, γ.w477719, w059286 k, w690420 M (w947723 rfl h)]
  have lo : ∀ {Z : w295602 e.s.N e.w.V} (c : e.w.V) Z' W, w135607 e.H e.μ Λ Z → w135607 e.H e.μ ⊤ (Z + c • Ψ Z' W) := fun c Z' W h =>
    w664606 (by rw [hΨ, mulVec_add, w303802 h, mulVec_smul, mulVec_mulVec _ _ (v139598 _ _ _), v747052]) fun _ _ => trivial
  obtain ⟨A, hA⟩ : ∃ A : w427199 e.s.N e.w.V, ∀ x i, (A *ᵥ x) i = if e.H.wt i ∈ Λ then x i else 0 :=
    ⟨diagonal fun i => if e.H.wt i ∈ Λ then 1 else 0, fun x i => by simp [mulVec_diagonal]⟩
  have a1 : ∀ {x}, w135607 e.H e.μ Λ x → A *ᵥ x = x := fun h => funext fun i => (hA _ i).trans
    (ite_eq_left_iff.2 fun n => by_contra fun z => n (h i (Ne.symm z)).2)
  have a2 : ∀ {x}, w135607 e.H e.μ ⊤ x → w135607 e.H e.μ Λ (A *ᵥ x) := fun h i z => by
    rw [hA, ite_ne_right_iff] at z
    exact ⟨(h i z.2).1, z.1⟩
  have a3 : ∀ {t x}, (∀ i, t ∣ x i) → ∀ i, t ∣ (A *ᵥ x) i := fun h i => by rw [hA]; split_ifs; exacts [h i, dvd_zero _]
  obtain ⟨s, s1, s2⟩ := w333840 v d (fun u z => -Ψ (A *ᵥ u) (z + (A *ᵥ u + -u))) fun I u u' z z' h k =>
    w059286 (w856394 I _ _ _ _ (w690420 A h) (w947723 k (w947723 (w690420 A h) (w059286 h))))
  obtain ⟨r, r1, r2⟩ := w333840 v d (fun W Z => Ψ Z W) fun I u u' z z' h k => w856394 I _ _ _ _ k h
  refine ⟨fun z => A *ᵥ s z, fun z => z + (A *ᵥ s z + -s z), fun z h => ?_⟩
  have q := (s1 z _).2 rfl
  have l1 : w135607 e.H e.μ Λ (A *ᵥ s z) := a2 (by rw [← q, smul_neg, ← neg_smul]; exact lo _ _ _ h)
  have q' : A *ᵥ s z + π • Ψ (A *ᵥ s z) (z + (A *ᵥ s z + -s z)) = z + (A *ᵥ s z + -s z) := by linear_combination (norm := module) -q
  have w079641 := q' ▸ lo π _ _ l1
  have d1 : ∀ i, π ∣ (s z - z) i := fun i => by rw [sub_eq_iff_eq_add'.2 q.symm]; exact dvd_mul_right _ _
  have w : ∀ {z}, w135607 e.H e.μ Λ z → z + (A *ᵥ s z + -s z) - z = A *ᵥ (s z - z) - (s z - z) := fun h => by rw [mulVec_sub, a1 h]; abel
  have az : A *ᵥ (z + (A *ᵥ s z + -s z)) = z := by rw [mulVec_add, mulVec_add, a1 h, a1 l1, mulVec_neg, add_neg_cancel, add_zero]
  refine ⟨l1, w079641, ?_, fun i => ⟨fun m => (if_pos m).symm.trans ((hA _ i).symm.trans (congrFun az i)), by
      rw [w h]; exact dvd_sub (a3 d1 i) (d1 i), by have := a3 d1 i; rwa [mulVec_sub, a1 h] at this⟩, fun t z' h' => ⟨fun c i => by
      rw [w h, w h', sub_sub_sub_comm, ← mulVec_sub]; exact dvd_sub (a3 (s2 t z z' c) i) (s2 t z z' c i), fun c => ?_⟩⟩
  · dsimp only
    generalize z + (A *ᵥ s z + -s z) = W at *
    generalize A *ᵥ s z = Z at *
    have w166225 : w135607 e.H e.μ ⊤ Z := fun i z => ⟨(l1 i z).1, trivial⟩
    have w285968 : w135607 e.H e.μ ⊤ (-W) := fun i z => w079641 i (neg_ne_zero.1 z)
    have := v.2
    have z : ∀ x, mk (Ideal.span {(p : e.w.V)}) (π * x) = 0 := fun x => eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (d.mul_right x))
    refine γ.w057009 (w939312 (w939312 (γ.w107602 w285968) a) (γ.w107602 w166225)) (γ.w658578 (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : e.w.V)})) ?_) ?_
    · rw [Matrix.map_mul, Matrix.map_mul, show (1 + π • M).map (mk _) = (1 : w427199 _ e.w.V).map (mk _) from Matrix.ext fun i j =>
        (map_add _ _ _).trans (add_eq_left.2 (z _)), γ.w477719 _ (-W), w059286 (show mk _ ∘ W = mk _ ∘ Z from q' ▸ funext fun i =>
        (map_add _ _ _).trans (add_eq_left.2 (z _))), ← γ.w477719, ← Matrix.map_mul, ← Matrix.map_mul, mul_one, γ.w881410 l1, ← w745825, v879687,
        mul_one, v747052, add_sub_cancel]
      exact isUnit_one.map (mk _).mapMatrix
    · rw [← mulVec_mulVec, ← mulVec_mulVec, γ.w587601 l1, add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
        mulVec_smul, ← hΨ, mulVec_add, γ.w587601 w285968, γ.w018129 w285968 w166225, mulVec_add, mulVec_add, γ.w749617, w303802 w285968, w303802 w166225, add_assoc, q']
      simp
  have w105579 := (r1 z' _).2 rfl
  have w166225 := a2 (w105579 ▸ lo π _ _ h')
  have w358612 : A *ᵥ (z' + (A *ᵥ r z' - r z')) = z' := by rw [mulVec_add, mulVec_sub, a1 h', a1 w166225, sub_self, add_zero]
  refine ⟨_, w166225, (congrArg _ ((s1 _ _).1 (by
    rw [w358612, show A *ᵥ r z' + (z' + -(z' + (A *ᵥ r z' - r z'))) = r z' by abel]
    linear_combination (norm := module) -w105579)).symm).trans w358612, fun i => ?_⟩
  have := a3 (x := r z' - r (A *ᵥ s z)) (fun i => by
    convert dvd_add ((dvd_mul_left t π).trans (r2 t _ _ c i)) (c i) using 1
    simp only [Pi.sub_apply]
    ring) i
  rwa [mulVec_sub, ← (r1 _ _).1 q', az] at this

open MvPowerSeries in
theorem w481299 (m : ℕ) : ∃ ev : (Fin m → e.w.V) → MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, (∀ w k, ev w (X k) = p * w k) ∧
    ∀ F ρ t w w', (∀ k, ρ ∣ w k ∧ ρ ∣ w' k ∧ t ∣ w k - w' k) →
      ρ * t ∣ ev w F - ev w' F - ∑ k, p * coeff (Finsupp.single k 1) F * (w k - w' k) := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  choose ev e1 e2 using fun w : Fin m → e.w.V => w442963.w380268 v.2 (.id _) (fun k => p * w k) fun _ => Ideal.mul_mem_right _ _ mp
  have w994276 : ∀ F t w w', (∀ k, t ∣ w k - w' k) → t ∣ ev w F - ev w' F := fun F t w w' h => by
    obtain rfl | t0 := eq_or_ne t 0
    · rw [show w = w' from funext fun k => sub_eq_zero.1 (zero_dvd_iff.1 (h k)), sub_self]
    obtain ⟨k, l⟩ := v447657 (v176317.trans_lt (v527400 (e := e))) t0
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun (w442963.v849161 (f := (mk (Ideal.span {t})).comp (ev w))
      (g := (mk (Ideal.span {t})).comp (ev w')) (w971575 (I := (Ideal.span {(p : e.w.V)}).map (mk (Ideal.span {t}))) (J := ⊥) (k := k) inferInstance bot_le
        (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (l.trans Ideal.mk_ker.ge)))
      (fun i => Ideal.mem_map_of_mem _ (e2 w i ▸ Ideal.mul_mem_right _ _ mp)) (fun c => congrArg _ ((e1 w c).trans (e1 w' c).symm))
      fun i => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (show t ∣ ev w (X i) - ev w' (X i) by
        rw [e2, e2, ← mul_sub]; exact (h i).mul_left _))) F))
  have e0 : ev 0 = constantCoeff := w442963.v849161 v.2 (fun i => e2 0 i ▸ Ideal.mul_mem_right _ _ mp) (fun c => by simp [e1])
    fun i => by simp [e2]
  refine ⟨fun w => ⟨ev w, e1 w⟩, e2, fun F ρ t w w' h => ?_⟩
  obtain ⟨g, hg, -⟩ := w442963.v989340 F
  have c : ∀ k, coeff (Finsupp.single k 1) F = ev 0 (g k) := fun k => by
    rw [hg, map_add, map_sum, coeff_C, if_neg (by simp), zero_add, Finset.sum_eq_single k (fun i _ n => X_dvd_iff.1 (dvd_mul_right _ _) _
      (Finsupp.single_eq_of_ne n)) (by simp), e0]
    simpa [X_def] using coeff_add_monomial_mul (Finsupp.single k 1) 0 (g k) 1
  convert Finset.dvd_sum (s := Finset.univ) fun k _ => (dvd_add (mul_dvd_mul (w994276 (g k) ρ w 0 fun k => by simpa using (h k).1) (h k).2.2)
    (mul_dvd_mul (h k).2.1 (w994276 (g k) t w w' fun k => (h k).2.2))).mul_left (p : e.w.V) using 1
  change ev w F - ev w' F - _ = _
  simp only [c]
  rw [hg]
  simp only [map_add, map_sum, map_mul, e1, e2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end w581521.w438664.w806956
