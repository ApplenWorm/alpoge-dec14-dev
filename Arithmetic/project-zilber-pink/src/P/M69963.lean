import P.M76546
import P.M80349
import P.M62253
import P.M45754
import P.M13995
import P.M04082

set_option autoImplicit false
noncomputable section
namespace w399838.w881619.w345090
open w581521 w581521.v568754 Matrix MvPolynomial Set w399838.B.w625294 w174642.B w174642.w370419
variable {D : w063846} {Γ Γ' : Subgroup (w473129 D.n)} {M k n r δ a b s : ℕ} {Θ : Fin r → w196953 D.L D.y₀ → ℂ} {γ t : w473129 D.n} {y y' : w295602 D.n ℝ}
  {V W : Set (w295602 D.n ℝ)} {K : Set ℂ} {ω ω' : ℝ}

theorem w079639 {f} (l : Γ' ≤ Γ) (z : w232148 D.L D.y₀ Γ k f) : w232148 D.L D.y₀ Γ' k f := ⟨z.holo, z.wt, fun γ g => z.inv γ (l g), z.bdd⟩
theorem w211252 (h : ∀ i, w232148 D.L D.y₀ Γ k (Θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous n) :
    w232148 D.L D.y₀ Γ (k * n) fun B => eval (Θ · B) P := by
  rw [show (fun B => eval (Θ · B) P) = ∑ d ∈ P.support, (fun _ => P.coeff d) * ∏ i, Θ i ^ d i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => w686981) w559472 fun d m => ?_
  have e : ∑ i, d i = n := by rw [← p (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have := w186820 (k := 0) (f := fun _ => P.coeff d) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff d‖ ^ 2,
    fun _ _ _ => by simp⟩ (w426605 Finset.univ fun i => w468676 (h i) (d i))
  rwa [zero_add, ← Finset.mul_sum, e] at this
theorem w067909 (h : ∀ i, w232148 D.L D.y₀ Γ k (Θ i)) (c : w651722 D.L D.y₀ Θ K δ V) : v468098 D.L D.y₀ Γ (k * δ) V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (Θ · B) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun _ => ⟨fun w => ?_, fun w P m => ?_⟩⟩
  · rintro _ ⟨P, m, n, o, rfl⟩
    exact ⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), w211252 h (homogeneousComponent_isHomogeneous n P)⟩
  · rintro _ ⟨P, m, n, o, rfl⟩ B u
    exact (w558391.v532100 P _).1 (fun s z => w P m _ ⟨y, rfl, B, u, s, z, rfl⟩) n o
  · rintro _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact (w558391.v532100 P (Θ · B)).2 (fun n o => w _ ⟨P, m, n, o, rfl⟩ B u) s z
theorem w625835 (fr : w640954) {ι : Type} (S : Finset ι) {f : ι → Set (w295602 D.n ℝ)} (h : ∀ i ∈ S, v468098 D.L D.y₀ Γ δ (f i)) :
    v468098 D.L D.y₀ Γ (S.card * δ) (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun f m => m ▸ ⟨0, Nat.zero_le _, w529992⟩, Set.ext fun y => ⟨by simp, fun ⟨u, w⟩ =>
      (tor fr u).elim fun B z => absurd (w 1 rfl B z.1) one_ne_zero⟩⟩
  | insert a S n i =>
    obtain ⟨T', t', e'⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨T, t, e⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, e', e, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
    refine ⟨image2 (· * ·) T T', forall_mem_image2.2 fun f m g m' => ?_, Set.ext fun y => ⟨?_, fun ⟨u, w⟩ => ?_⟩⟩
    · obtain ⟨k, l, z⟩ := t f m
      obtain ⟨k', l', z'⟩ := t' g m'
      exact ⟨_, add_le_add l l', w186820 z z'⟩
    · rintro (⟨u, w⟩ | ⟨u, w⟩) <;> refine ⟨u, forall_mem_image2.2 fun f m g m' B z => ?_⟩
      exacts [mul_eq_zero_of_left (w f m B z) _, mul_eq_zero_of_right _ (w g m' B z)]
    obtain ⟨B, z, o⟩ := tor fr u
    refine or_iff_not_imp_left.2 fun x => ⟨u, fun g m' => (t' g m').elim fun _ v => o _ _ _ v.2 (by_contra fun c => x ⟨u, fun f m =>
      (t f m).elim fun _ v => o _ _ _ v.2 ((mul_eq_zero.1 (w _ (mem_image2_of_mem m m') B z)).resolve_right c)⟩)⟩
theorem w812870 (c : w651722 D.L D.y₀ Θ K ω V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ K, σ z = z) (m : y ∈ V) (u : y' ∈ D.X)
    (e : (σ ∘ ·) '' v439092 D.L D.y₀ Θ {y} = v439092 D.L D.y₀ Θ {y'}) : y' ∈ V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨u, fun P p => e ▸ forall_mem_image.2 fun x w => ?_⟩
  have : MvPolynomial.map σ.toRingHom P = P := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (f _ ((g P p).2 d))
  rw [← this, eval_map]
  exact (eval₂_comp σ.toRingHom x P).symm.trans (by rw [m.2 P p x w, map_zero])
variable (lv : w581521.F.w249175)
include lv
theorem w253126 (h : ∀ i, w232148 D.L D.y₀ Γ k (Θ i)) (l : Γ ≤ D.w499190 M) (g : γ ∈ Γ) (y : w295602 D.n ℝ) :
    v439092 D.L D.y₀ Θ {v089970 γ y} = v439092 D.L D.y₀ Θ {y} := by
  have c : ∀ γ ∈ Γ, ∀ y, v439092 D.L D.y₀ Θ {y} ⊆ v439092 D.L D.y₀ Θ {v089970 γ y} := by
    rintro γ g y _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact ⟨_, rfl, v481252 γ B, w677642 (v905798 lv (l g)) u, s, z, funext fun i => congrArg (s * ·) ((h i).inv γ g _ B u).symm⟩
  exact ((c _ (inv_mem g) _).trans_eq (by rw [w303234])).antisymm (c γ g y)
theorem w225675 : ∀ γ ∈ D.w499190 1, ∀ β ∈ D.w499190 M, γ * β * γ⁻¹ ∈ D.w499190 M := fun γ g β u =>
  ((lv D M).1 _).2 ⟨v905798 lv (mul_mem (mul_mem g (w648609 lv (v905798 lv u))) (inv_mem g)), fun i j => by
    rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by
      rw [mul_apply]; exact Finset.dvd_sum fun l' _ => ((((lv D M).1 β).1 u).2 l' l).mul_left _) _⟩
theorem w253389 (hg : w317122 D 1 b) (w899098 : v185394 D.L D.y₀ Γ s) (g : γ ∈ D.w499190 1) :
    ∃ t ∈ D.w499190 1, (∀ i j, |t.1 i j| ≤ ((D.n * b + 1) ^ s : ℕ)) ∧ γ * t⁻¹ ∈ Γ := by
  obtain ⟨T, t1, t2⟩ := w899098.2
  obtain ⟨Q, _, o, w802905, w012489, -, w179563, -⟩ := B.w529675.w550552 (Λ := D.w499190 1) fun γ g => t2 γ (v905798 lv g)
  have : Nonempty Q := ⟨(w179563 1 (one_mem _)).choose⟩
  obtain ⟨l, l1, w079641, w166225⟩ := w651187.w538594 (Γ.subgroupOf (D.w499190 1)) (w012489.trans_ne Fintype.card_ne_zero) {g | w421579 b (g : w473129 D.n)} (fun ⟨x, hx⟩ => by
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.w499190 1 ∧ w421579 b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    refine Exists.snd (p := fun hy : x ∈ D.w499190 1 => (⟨x, hy⟩ : D.w499190 1) ∈ Submonoid.closure {g : D.w499190 1 | w421579 b (g : w473129 D.n)}) ?_
    clear hx
    induction h1 using Submonoid.closure_induction with
    | mem y h => exact h.elim (fun h => ⟨h.1, Submonoid.subset_closure h.2⟩) fun h =>
        ⟨inv_mem_iff.1 h.1, Submonoid.subset_closure fun i j => (h.2 i j).symm⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul x y _ _ a c => exact ⟨mul_mem a.fst c.fst, mul_mem a.snd c.snd⟩) (⟨γ, g⟩ : D.w499190 1)⁻¹
  refine ⟨(l.prod.1)⁻¹, inv_mem l.prod.2, fun i j => (w651187.w365851 l l1 i j).2.trans ?_, w166225⟩
  exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (w079641.le.trans (w012489.trans_le (w802905.trans t1)))
theorem w992969 (g : t ∈ D.w499190 1) (z : ∀ i j, |t.1 i j| ≤ (a : ℕ)) {A : Set (w295602 D.n ℤ)} (a1 : ∀ x ∈ A, ∀ i, (|x i| : ℝ) ≤ ω)
    (h : D.Sub (Submodule.span ℚ (w684624 '' A))) (o : D.n * (a * ω) ≤ ω') :
    w571007 D.L D.y₀ Γ ω' (w059429 Γ (v089970 t '' v232593 D.L D.y₀ (Submodule.span ℚ (w684624 '' A)))) := by
  refine ⟨(t.1 *ᵥ ·) '' A, forall_mem_image.2 fun x m i => le_trans ?_ o, ?_⟩
  · rw [mulVec, dotProduct, Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ω) fun j _ => by
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (by exact_mod_cast z i j) (a1 x m j) (abs_nonneg _) a.cast_nonneg).trans_eq (by simp))
  change D.Sub (Submodule.span ℚ (w684624 '' _)) ∧ _ = w059429 Γ (v232593 D.L D.y₀ (Submodule.span ℚ (w684624 '' _)))
  rw [show w684624 '' ((t.1 *ᵥ ·) '' A) = (w656176 ℚ t).mulVecLin '' (w684624 '' A) by
    rw [image_image, image_image]; exact congrArg (· '' A) (funext fun x => funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i),
    ← Submodule.map_span]
  generalize Submodule.span ℚ (w684624 '' A) = U at h
  have e : w343542 (w656176 ℚ t) = w656176 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ w398963 (U.map (w656176 ℚ t).mulVecLin) ↔ ∃ y ∈ w398963 U, v089970 t y = x := fun x => by
    rw [L.w211200, e]
    rfl
  refine ⟨?_, congrArg _ (Subset.antisymm (forall_mem_image.2 fun y u => ⟨w893910 lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_)⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, w787498 (v905798 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (w303234 t y)).mp (w893910 lv (inv_mem g) u.1), v⟩, rfl⟩
end w399838.w881619.w345090
