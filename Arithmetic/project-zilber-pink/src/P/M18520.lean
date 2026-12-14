import P.M13224

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888
open Matrix
theorem w669559 (D : w063846) {c : ℕ} (hc : w399838.v683949.w201855 D c) : ∀ (x : w295602 D.n ℝ) (δ : w427199 D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.w039537 δ y = y ↔ y = x) → w234091.w591806 (w040362 δ) B →
      ∃ t : w295602 D.n ℤ, E.w290982 D ⊤ t x ∧ ∀ i, |t i| ≤ (B + w245364 D + 2) ^ c := by
  classical
  intro x δ B hδ hx hfix w292968
  have hxV : x ∈ w398963 (w040362 δ) := w194243.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ w040362 δ, MvPolynomial.eval a (w616231 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, w463910 D 0⟩
  have w095346 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, w463910 D 0⟩
  have w800715 : ∀ j < Nat.find ex, ∀ a ∈ w040362 δ, MvPolynomial.eval a (w616231 D.L j) = 0 := by
    intro j hj a ha
    by_contra w713276
    exact Nat.find_min ex hj ⟨a, ha, w713276⟩
  have hsub : D.Sub (w040362 δ) := fun u hu u' hu' => w527828.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, w527828.1 hu, w527828.1 hu'])
  have w504272 : D.w496948 (w040362 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ w398963 (w040362 δ), ad D.L ℝ y *ᵥ w729349 u ∈ w398963 (w040362 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, w573381, rfl⟩ := hy
        rw [w581521.v286093.w691207, ← w581521.v286093.w149188]
        exact w581521.v286093.w990276 (hsub v w573381 u hu)
      | zero => simp [w581521.L.w611040]
      | add y z _ _ hy hz =>
        rw [w581521.L.w512220, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [w581521.L.w758509, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (w616231 D.L (Nat.find ex)).totalDegree ≤ w245364 D :=
    Finset.single_le_sum (f := fun j => (w616231 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', w847660, w462405, w700477⟩ := hc (w040362 δ) x B (w245364 D) _ w504272 w292968 hκ w095346
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (w194243.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, w747995 δ x' (connectedComponentIn_subset _ _ hx) hxV _ w800715 t w847660 w462405, w700477⟩
end w581521.w209888
namespace w581521.w209888.w063860
open Matrix w581521.L
open w624951.E (w743646)
open w692049 (w277309)
theorem w709523 {w608293 : ℕ} {D : w063846} (w833574 : w399838.v683949.w094225 D w608293) (w595371 : w399838.v683949.w220639) {C : ℝ} (_ : ⌈C⌉₊ ≤ w608293) (c : ℝ) : ∃ b ≤ w399838.A 30 w608293, ∀ P,
    w399838.v683949.B.w071136 D P P c C → ∀ x (δ δ' : w427199 D.n ℚ) (N : ℕ) A B, D.v035323 P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → w277309 A = (N : ℚ) • δ → w277309 B = (N : ℚ) • δ' → (∀ y ∈ D.X, w343542 δ *ᵥ y = y ↔ y = x) →
    ∃ t : w295602 D.n ℤ, E.w290982 D ⊤ t x ∧ |t ⬝ᵥ w825663 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  have w774495 := w833574.w641148
  have := w833574.sz.1
  obtain ⟨c₁, _, h₁⟩ := w595371 D.n w608293 w774495 this
  obtain ⟨c₂, _, h₂⟩ := w833574.w727795
  replace h₂ := w669559 D h₂
  obtain ⟨b, w283160, hb⟩ := w399838.v683949.B.w717619 (f := fun q => (∑ i, ∑ j, (w825663 D.L ℤ i j).natAbs) *
    (((⌈C⌉₊ * (q * q * (D.n + 1)) + q + 2) ^ c₁ + w245364 D + 2) ^ c₂) ^ 2) (by repeat' first | exact .v011996 | exact .w220534 _ | apply w543396.v505362.add | apply w543396.v505362.mul | apply w543396.v505362.pow)
  refine ⟨b, w283160.trans (by
    have := w399838.v683949.B.w488505 w774495 w833574.sz
    have : w245364 D ≤ w399838.A 2 w608293 := (w399838.v683949.B.w927159 D).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
    beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun P hC x δ δ' N A B r m h i w314287 a a' f => ?_⟩
  have i' : w343542 δ * w343542 δ' = 1 := by rw [← w932100, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have w353001 : (w343542 δ)ᵀ * D.w569409 (w343542 δ *ᵥ x) = D.w569409 x * w343542 δ' := by
    change _ * -(w825663 D.L ℝ * w178655 D.L _) = -(w825663 D.L ℝ * w178655 D.L x) * _
    rw [w954675.w178655 (w381899 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, w954675.w825663 (w381899 h) i']
  rw [(f x m).2 rfl] at w353001
  have w925231 : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (w418333 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have w236842 := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [w744206 a, w744206 a', transpose_smul, smul_mul_assoc, mul_smul_comm, w353001])
    (by positivity) (by
      rw [w925231, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have w130284 : w234091.w475849.v468098 (w040362 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : w427199 D.n ℤ) : w427199 D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (w236842 p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [w527828, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : w684624 ((A - (N : ℤ) • (1 : w427199 D.n ℤ) : w427199 D.n ℤ) p) = (N : ℚ) • (δ - 1 : w427199 D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [w684624, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 w314287.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ w130284)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem w374339 {w608293 : ℕ} {D : w063846} (w833574 : w399838.v683949.w094225 D w608293) (w595371 : w399838.v683949.w220639) :
    ∃ b ≤ w399838.A 30 w608293, w399838.w693945.w236842 (fun h : w391856 ∧ w926680.v782114 D => h.1 D h.2) b := by
  obtain ⟨c, PP, w293067, -, -, C, w246440, bs⟩ := w399838.v683949.B.v040221 w833574.red
  obtain ⟨b, w283160, hb⟩ := w709523 w833574 w595371 w246440 c
  refine ⟨b, w283160, fun x δ N h ⟨w314287, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := w293067 x m
  have u := w234091.w380002.v905798 g
  have u' := w234091.w380002.v905798 (inv_mem g)
  have e : ∀ y, w343542 (w430843 γ * δ * w430843 γ⁻¹) *ᵥ y = v089970 γ (w343542 δ *ᵥ v089970 γ⁻¹ y) := fun y => by
    rw [w932100, w932100, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (v286093.w555126 γ), congrFun (v286093.w555126 γ⁻¹)]
  have k : ∀ y, v089970 γ⁻¹ (v089970 γ y) = y := fun y => by rw [← v286093.w963817, inv_mul_cancel, v286093.v834731]
  have k' : ∀ y, v089970 γ (v089970 γ⁻¹ y) = y := fun y => by rw [← v286093.w963817, mul_inv_cancel, v286093.v834731]
  have z : ∀ {A ε}, w277309 A = (N : ℚ) • ε → w277309 (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (w430843 γ * ε * w430843 γ⁻¹) := fun q => by
    rw [w418333, w418333, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : w430843 γ * w430843 γ⁻¹ = 1 ∧ w430843 γ⁻¹ * w430843 γ = 1 := w619373 γ
  obtain ⟨t, p, s⟩ := hb P (bs P hP P hP) _ (w430843 γ * δ * w430843 γ⁻¹) (w430843 γ * δ⁻¹ * w430843 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨w954675.mul (w954675.mul (w787498 u) h.1) (w787498 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (w430843 γ⁻¹), ← mul_assoc (w430843 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    w314287 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) le_rfl)))⟩
  · have := w954675.w059037 (w787498 (R := ℚ) u) v (w430843 γ⁻¹ *ᵥ w684624 t)
    rw [mulVec_mulVec _ (w656176 ℚ γ) (w430843 γ⁻¹), show w656176 ℚ γ * w430843 γ⁻¹ = 1 from i.1, one_mulVec, show w430843 γ⁻¹ *ᵥ w684624 t = _ from (v286093.w680328 _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← w506176, show w343542 (w656176 ℚ γ) *ᵥ w729349 v = _ from congrFun (v286093.w555126 γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((w954675.w059037 (w787498 (R := ℝ) u) x (w729349 v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← w954675.w825663 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
end w581521.w209888.w063860
namespace w581521.w209888
open Matrix
theorem w231140 (S : w911996) : w399838.v683949.w007594 S := by
  rintro w595371 D w608293 w833574 ⟨c, _, hc⟩ pt
  have w774495 := w833574.w641148
  have : w608293 ≤ w608293 := le_rfl
  obtain ⟨b, _, hb⟩ := w063860.w374339 w833574 w595371
  obtain ⟨y, k, η, w660186, hh, m, _, hm⟩ : ∃ y k, ∃ η : ℝ, (S.C D).w231743 k y ∧ (S.C D).v489348 k y η ∧
      ∃ m ≤ w399838.A 2 w608293, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    let ⟨y, k, p, q, d⟩ := pt
    ⟨y, k, _, p, q, w608293 + w608293 + 3, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right d w608293) 3).trans Nat.lt_two_pow_self.le⟩
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  refine ⟨(m + b) * c, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) w660186 hh ⟨v286093.w536226 w660186.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [w684624]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [w904763]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [w904763]; exact w581521.L.w889875⟩ (by rw [w904763]; exact hp) ht
  obtain ⟨k', -, hfin, w012825, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have w948457 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) w948457 c
  refine ⟨k', w012825, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX
end w581521.w209888
