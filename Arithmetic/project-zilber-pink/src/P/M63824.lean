import P.M76490

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
variable {n : ℕ} {D : w063846} {x y v p : w295602 D.n ℝ} {T : ℝ}

theorem v842903 {α : Type} (S : ℕ → Finset α) (μ : ℕ → ℕ) (a₀ : α) {B : ℝ}
    (h : ∀ K, ∑ k ∈ Finset.range K, (S k).card * (μ k : ℝ)⁻¹ ≤ B) : ∃ (p : ℕ → α) (m : ℕ → ℕ),
      (∀ k, ∀ a ∈ S k, ∃ i, p i = a ∧ m i = μ k) ∧ (∀ i, p i = a₀ ∧ m i = 0 ∨ ∃ k, p i ∈ S k ∧ m i = μ k) ∧
        ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ B := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Σ k, S k)
  refine ⟨Function.extend e (·.2.1) fun _ => a₀, Function.extend e (μ ·.1) 0, fun k a m =>
    ⟨e ⟨k, a, m⟩, he.extend_apply _ _ _, he.extend_apply _ _ _⟩, fun i => ?_, fun s => ?_⟩
  · by_cases k : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := k
      exact .inr ⟨a.1, by rw [he.extend_apply]; exact a.2.2, he.extend_apply _ _ _⟩
    · exact .inl ⟨Function.extend_apply' _ _ _ k, Function.extend_apply' _ _ _ k⟩
  rw [← Finset.sum_preimage e s he.injOn _ fun i _ k => by rw [Function.extend_apply' _ _ _ k]; simp]
  simp only [he.extend_apply]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := (Finset.range ((s.preimage e he.injOn).sup (·.1) + 1)).sigma
    fun _ => Finset.univ) (fun a m => Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := (·.1)) m)),
      Finset.mem_univ _⟩) fun _ _ _ => by positivity) (le_trans (le_of_eq ?_) (h ((s.preimage e he.injOn).sup (·.1) + 1)))
  rw [Finset.sum_sigma]
  simp

theorem w488423 (n : ℕ) : ∃ r : ℕ, ∀ K, ∑ k ∈ Finset.range K, (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k) ≤ 2 ^ r := by
  have s := ((summable_nat_add_iff 3).2 (Real.summable_pow_mul_exp_neg_nat_mul n one_pos)).mul_left (2 ^ n * Real.exp 3)
  refine (pow_unbounded_of_one_lt _ one_lt_two).imp fun r a K => le_trans (Finset.sum_le_sum fun k _ => ?_)
    ((s.sum_le_tsum _ fun _ _ => by positivity).trans a.le)
  rw [mul_mul_mul_comm, ← mul_pow, ← Real.exp_add]
  push_cast
  gcongr <;> linarith

def v692636 (v : w295602 D.n ℝ) : Prop := ∀ y : w295602 D.n ℝ, ⁅v, ⁅v, ⁅v, y⁆⁆⁆ = 0
theorem v692636.w942729 (h : v692636 v) (c : ℝ) : v692636 (c • v) := fun y => by simp only [smul_lie, lie_smul, h y, smul_zero]
theorem w237472 (h : v692636 v) (y : w295602 D.n ℝ) : w790841 D v y = y + ⁅v, y⁆ + (2 : ℝ)⁻¹ • ⁅v, ⁅v, y⁆⁆ := by
  refine ((N.w303720.w115321 (ad D.L ℝ v) y).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun k m => ?_)).trans ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt Finset.mem_range.2 m))
    rw [pow_add, pow_three, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ y = 0 from h y, mulVec_zero,
      smul_zero]
  · show _ = y + ad D.L ℝ v *ᵥ y + (2 : ℝ)⁻¹ • ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ y
    simp [Finset.sum_range_succ, pow_two]

theorem w317477 (a : v ∈ w061356 D.n) (h : v692636 v) : ∃ γ ∈ D.w499190 3, ∀ y, v089970 γ y = w790841 D ((6 : ℝ) • v) y := by
  have k : ∀ v ∈ w061356 D.n, v692636 v → ∃ A : w427199 D.n ℤ, w217210 3 A 1 ∧ ∀ y, A.map (Int.cast : ℤ → ℝ) *ᵥ y = w790841 D ((6 : ℝ) • v) y := by
    rintro _ ⟨b, rfl⟩ h
    refine ⟨1 + 3 • (2 • ad D.L ℤ b + 6 • (ad D.L ℤ b * ad D.L ℤ b)), fun i j => by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact Dvd.intro _ rfl, fun y => ?_⟩
    rw [w237472 (h.w942729 6)]
    show (Int.castRingHom ℝ).mapMatrix _ *ᵥ y = _
    simp only [map_add, map_nsmul, map_mul, map_one, ← N.w931005.w737859, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
      smul_lie, lie_smul]
    show y + 3 • (2 • ⁅w059000 _ b, y⁆ + 6 • ⁅w059000 _ b, ⁅w059000 _ b, y⁆⁆) = _
    module
  obtain ⟨A, c, e⟩ := k v a h
  obtain ⟨A', -, e'⟩ := k (-v) (neg_mem a) (by simpa using h.w942729 (-1))
  have i : A * A' = 1 := mulVec_injective (funext fun b => w189024 (by
    rw [← mulVec_mulVec, w454314, w454314, e, e', smul_neg, (w530703 D).inv, one_mulVec]))
  have m := mem_connectedComponentIn D.mem
  refine ⟨⟨A, A', i, mul_eq_one_comm.1 i⟩, w728312 (w033987 fun u w => ?_) m ?_ c, e⟩
  · exact (e _).trans (((w530703 D).lie _ u w).trans (congrArg₂ _ (e u).symm (e w).symm))
  · exact Set.mem_of_eq_of_mem (e _) ((w530703 D).mem _ _ m)

theorem v490912 (l : D.n ≤ n) {c : ℝ} (hc : 14 + 10 * n ≤ c) (hp : p ∈ D.X) (a : v ∈ w061356 D.n) (h : v692636 v) {m : ℕ}
    (z : m ≠ 0 → v ≠ 0) (q : (6 * m) ^ 2 * 𝐐[D, p] v v ≤ 1) (k : w056596 D 1 y p) :
    ((m + 1 : ℕ) : ℕ∞) ≤ {γ ∈ D.w499190 3 | w056596 D c (v089970 γ y) p}.encard := by
  choose γ g e using fun j : ℕ => w317477 (w675554 (c := j) ⟨j, rfl⟩ a) (h.w942729 j)
  have C := w130284 hp
  simp only [smul_smul] at e
  rw [← Finset.card_range (m + 1), ← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard_of_injOn (f := γ) (fun j r => ⟨g j, (w314604 (g j)).2 y k.1, ?_⟩) fun i r j r' u => by_contra fun ne => ?_
  · have r' : (j : ℝ) ≤ m := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 r))
    have w456038 := (w128473 _ _ _).trans_le k.2
    have w475049 := C.w639026 (y - p) p
    have w303567 : ∀ u, 𝐐[D, p] ⁅(6 * j : ℝ) • v, u⁆ ⁅(6 * j : ℝ) • v, u⁆ ≤ 𝐐[D, p] u u := fun u => (C.v840495 _ _).trans
      (mul_le_of_le_one_left (C.w374192 _) ((w857025 _ _).trans_le (le_trans (by have := C.w374192 v; gcongr) q)))
    have n' : (D.n : ℝ) ≤ n := Nat.cast_le.2 l
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [sub_add_cancel] at w475049
    rw [← w128473, e, w237472 (h.w942729 _), add_sub_right_comm, add_sub_right_comm]
    refine (C.w639026 _ _).trans (le_trans ?_ (hc.trans (le_self_pow₀ (by linarith) two_ne_zero)))
    rw [w857025]
    linarith [C.w639026 (y - p) ⁅(6 * j : ℝ) • v, y⁆, w303567 y, w303567 ⁅(6 * j : ℝ) • v, y⁆, w544884 (w915505 hp)]
  · have w456038 : ∀ y : w295602 D.n ℝ, ⁅v, ⁅v, y⁆⁆ = 0 → ⁅v, y⁆ = 0 := fun y o => by
      have := (e i y).symm.trans (u ▸ e j y)
      simp only [w237472 (h.w942729 _), smul_lie, lie_smul, o, smul_zero, add_zero, add_right_inj] at this
      exact by_contra fun w => ne (by simpa using smul_left_injective ℝ w this)
    have := Finset.mem_range.1 r
    have := Finset.mem_range.1 r'
    exact z (by omega) (C.w105234 fun y => w456038 y (w456038 _ (h y)))

variable (D) in
def w491573 (n : ℕ) (T : ℝ) (k : ℕ) (a : (w295602 D.n ℝ × w295602 D.n ℝ) × w473129 D.n × (Fin D.n → ℤ)) : Prop := w676976 D a.1.2 a.2.1 T ∧ a.1.1 ∈ D.X ∧
  (∀ i, |(a.2.2 i : ℝ)| ≤ k + 1 ∧ 𝐐[D, a.1.1] (w007793 a.2.1 i) (w007793 a.2.1 i) ≤ Real.exp (-a.2.2 i) ^ 2 * T ∧
    (Real.exp (-a.2.2 i) * (w007793 a.2.1).repr a.1.1 i) ^ 2 ≤ T ^ (n + w221971 n + 4)) ∧
  ∃ v ∈ w061356 D.n, v692636 v ∧ (k ≠ 0 → v ≠ 0) ∧ 𝐐[D, a.1.1] v v ≤ Real.exp (-k) ^ 2 * T

theorem w985925 (l : D.n ≤ n) {T' C : ℕ} {h : w295602 D.n ℝ} (s : w421579 D T' C y x h) (u : T' ≤ T) : ∃ k P φ, w491573 D n T k ((y, x), P, φ) := by
  obtain ⟨P, a, ψ, S, B, rfl⟩ := w659545 s
  replace B := B.mono u
  have t := B.2.1
  have m := (w530703 D).mem h x B.1
  obtain ⟨o, ho⟩ := Finite.exists_max a
  have w456038 : ∀ i, ψ (a i) ≤ ⌊ψ (a o)⌋₊ + 1 := fun i => (S.mono (ho i)).trans (Nat.lt_floor_add_one _).le
  have w475049 : ∀ i (μ : ℝ), μ ≤ ψ (a (some i)) → 𝐐[D, w790841 D h x] (w007793 P i) (w007793 P i) ≤ Real.exp (-μ) ^ 2 * T := fun i μ r =>
    (w807418 S (w973318 i) fun _ q => r.trans (S.mono q)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  refine ⟨⌊ψ (a o)⌋₊, P, fun i => ⌊ψ (a (some i))⌋, B, m, fun i => ?_, ?_⟩
  · obtain ⟨j, e1, e2⟩ := S.v280951 (some i)
    refine ⟨abs_le.2 ⟨?_, (Int.floor_le _).trans (w456038 _)⟩, w475049 i _ (Int.floor_le _), ?_⟩
    · have : -((⌊ψ (a o)⌋₊ : ℤ) + 1) ≤ ⌊ψ (a (some i))⌋ := Int.le_floor.2 (by push_cast; linarith [w456038 j])
      exact_mod_cast this
    have r1 := (w426179 S j (e1 ▸ w166004 S i)).trans (mul_le_mul_of_nonneg_left ((B.v757872 l).2 i) (sq_nonneg _))
    have r2 := (w074208 m (w790841 D h x) i).trans (mul_le_mul ((w544884 (w915505 m)).trans (w548571 l t)) r1 ((w130284 m).w374192 _) (by positivity))
    have w080042 : Real.exp (-⌊ψ (a (some i))⌋) * Real.exp (-ψ (a j)) ≤ T ^ 2 := by
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.2 (show _ ≤ 1 by linarith [Int.lt_floor_add_one (ψ (a (some i)))])).trans ?_
      nlinarith [Real.exp_one_lt_d9]
    exact (mul_pow _ _ 2).trans_le (((mul_le_mul_of_nonneg_left r2 (sq_nonneg _)).trans_eq (by ring)).trans
      (w052607 t le_rfl (w977868 t (by positivity) w080042) (sq_nonneg _)))
  by_cases z : ⌊ψ (a o)⌋₊ = 0
  · exact ⟨0, zero_mem _, fun _ => zero_lie _, fun w => absurd z w, by rw [map_zero]; positivity⟩
  have p := Nat.pos_of_floor_pos (Nat.pos_of_ne_zero z)
  have p' : a none < a o := lt_of_not_ge fun w => by
    have := S.mono w
    rw [S.z.1, S.z.2.1] at this
    linarith
  rcases o with _ | i
  · exact absurd p' (lt_irrefl _)
  refine ⟨_, w386199 i, fun w => (w007793 P).ext_elem fun j => by_contra fun r => ?_, fun _ => (w007793 P).ne_zero i, w475049 i _ (Nat.floor_le p.le)⟩
  have := w448819.1 (S.F.w059037 _ _ _ (w973318 i) _ (S.F.w059037 _ _ _ (w973318 i) _ (S.F.w059037 _ _ _ (w973318 i) w (w448819.2 fun j _ =>
    show -a (some i) ≤ _ by
      obtain ⟨k, e, -⟩ := S.v280951 (some j)
      linarith [ho k])))) j (by simpa using r)
  linarith [ho (some j), S.z.1]

theorem w667991 (l : D.n ≤ n) (t : 2 ≤ T) (k : ℕ) : ∃ S : Finset (w295602 D.n ℝ),
    (S.card : ℝ) ≤ T ^ (e2 n + (w221971 n + 3 * n + 6 + 3) * n) * (2 * (k + 1) + 3) ^ n ∧ (∀ p ∈ S, ∃ a, w491573 D n T k a ∧ a.1.1 = p) ∧
      ∀ a, w491573 D n T k a → ∃ γ ∈ D.w499190 3, ∃ p ∈ S, w056596 D 1 (v089970 γ a.1.1) p := by
  classical
  have p : ∀ i, 0 ≤ T ^ i := pow_nonneg (by linarith)
  obtain ⟨S, c1, c2⟩ := v500975 l t (A := {a // w491573 D n T k a}) (ι := Fin D.n ⊕ Fin D.n) (·.1.1.2) (·.1.2.1) (·.2.1)
    (fun a => Sum.elim (fun i => T ^ (n + 1) * Real.exp (-a.1.2.2 i) * (w007793 a.1.2.1).repr a.1.1.1 i) (a.1.2.2 ·))
    (N := Sum.elim (fun _ => T ^ (w221971 n + 3 * n + 6)) fun _ => k + 1) (Sum.forall.2 ⟨fun _ => p _, fun _ => k.cast_add_one_pos.le⟩)
    fun a => Sum.forall.2 ⟨fun i => w085426 t (le_trans (le_of_eq (by rw [Sum.elim_inl]; ring))
      (w052607 t (w977868 t (p _) (le_refl (T ^ (n + 1)))) (a.2.2.2.1 i).2.2 (sq_nonneg _))) (by omega), fun i => (a.2.2.2.1 i).1⟩
  refine ⟨S.image (·.1.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun q m => ?_, fun a s => ?_⟩
  · rw [Fintype.prod_sum_type, ← mul_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (w052607 t le_rfl (w612665 t _ l) (by positivity)) (w487574 (by linarith [k.cast_nonneg (α := ℝ)]) l) (by positivity) (p _)
  · obtain ⟨a, -, e⟩ := Finset.mem_image.1 m
    exact ⟨_, a.2, e⟩
  obtain ⟨⟨a', s'⟩, m, v, q⟩ := c2 ⟨a, s⟩
  dsimp only at v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, (w314604 v).2 _ s.2.1, (w128473 _ _ _).ge.trans (w799273 s'.2.1 (P := a'.2.1) (sq_nonneg _)
    (R := fun i => T ^ (n + 1) * Real.exp (-a'.2.2 i)) (fun i => ?_) fun i => ?_).2⟩
  · have e : (a'.2.2 i : ℝ) = a.2.2 i := w877969 ⟨_, rfl⟩ ⟨_, rfl⟩ (q (.inr i))
    have := q (.inl i)
    simp only [Sum.elim_inl, ← e] at this
    rwa [v089970, w957068]
  · have := mul_le_mul_of_nonneg_left ((o097893 l t (p 1) le_rfl).trans (w487574 t (Nat.le_add_right _ 1))) (sq_nonneg (Real.exp (-a'.2.2 i)))
    exact (mul_le_mul_of_nonneg_left (s'.2.2.1 i).2.1 (sq_nonneg _)).trans ((le_of_eq (by ring)).trans (this.trans_eq (by ring)))

theorem w907786 (u : w905967) : w329354 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 0 n
  obtain ⟨r, hr⟩ := w488423 n
  refine ⟨(c + 1) * (e2 n + (w221971 n + 3 * n + 6 + 3) * n + 4 + r) + (14 + 10 * n), fun D X l s d => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D X l s d l
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (X + 2) ^ (c + 1) := ⟨_, rfl⟩
  have t : 2 ≤ T := hT ▸ Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero)
  have t0 : 0 < T := by linarith
  choose S s1 s2 w624511 using w667991 l t
  obtain ⟨p, m, e1, w376330, w694113⟩ := v842903 S (fun k => ⌊Real.exp k / (6 * T)⌋₊ + 1) D.y₀ fun K => le_trans (by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have a : (((⌊Real.exp k / (6 * T)⌋₊ + 1 : ℕ) : ℝ))⁻¹ ≤ T ^ 4 * Real.exp (-k) := by
      refine (inv_anti₀ (by positivity) ((Nat.lt_floor_add_one _).le.trans_eq (Nat.cast_succ _).symm)).trans ?_
      rw [inv_div, Real.exp_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ zero_le_two t 3]) (by positivity)
    exact (mul_le_mul (s1 k) a (by positivity) (by positivity)).trans_eq (by ring))
      (w052607 t (le_refl (T ^ (e2 n + (w221971 n + 3 * n + 6 + 3) * n + 4))) ((hr K).trans (pow_le_pow_left₀ zero_le_two t r))
        (Finset.sum_nonneg fun _ _ => by positivity))
  refine ⟨p, m, fun y hy => ?_, fun i => ?_, fun s => (w694113 s).trans ?_⟩
  · obtain ⟨T', -, -, t2, x, h, g⟩ := u y hy
    obtain ⟨k, P, φ, w⟩ := w985925 l g (T := T) (hT ▸ le_trans (by exact_mod_cast t2) (w487574 Y c.le_succ))
    obtain ⟨γ, a, q, b, w⟩ := w624511 k _ w
    obtain ⟨i, rfl, e⟩ := e1 k q b
    exact ⟨γ, a, i, e ▸ Nat.succ_pos _, w⟩
  · rcases w376330 i with ⟨a, b⟩ | ⟨k, a, b⟩
    · exact ⟨a ▸ mem_connectedComponentIn D.mem, fun _ _ => by simp [b]⟩
    obtain ⟨w, ⟨-, a1, -, v, a2, a3, w560602, w531508⟩, e⟩ := s2 k _ a
    rw [e] at a1 w531508
    rw [b]
    refine ⟨a1, fun y => v490912 l (by exact_mod_cast Nat.le_add_left _ _) a1 a2 a3 (fun z => w560602 fun o => z ?_) ?_⟩
    · rw [o, Nat.cast_zero, Real.exp_zero, Nat.floor_eq_zero, div_lt_one (by positivity)]
      linarith
    · have f := Nat.floor_le (show 0 ≤ Real.exp k / (6 * T) by positivity)
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left f (by norm_num)) 2) w531508 ((w130284 a1).w374192 _)
        (sq_nonneg _)).trans (le_trans (le_of_eq ?_) (inv_le_one_of_one_le₀ (show 1 ≤ T by linarith)))
      rw [Real.exp_neg]
      field_simp
  · rw [hT, ← pow_mul]
    exact w487574 Y (Nat.le_add_right _ _)

theorem w439705 : w920719 := fun _ _ => w907786

end w581521.w926680.U
