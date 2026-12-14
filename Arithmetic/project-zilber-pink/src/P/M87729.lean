import P.M46449
import P.M58596
import P.M95035

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w542701
open w581521 w581521.L w581521.w933418.w959494 Matrix Submodule Set
open w581521.LT.A (v083616)
variable {n m d : ℕ} {U : w508236 n} {x : w295602 n ℚ}

theorem w775305 {K : Type} [Field K] {S : Set (w295602 n K)} {l x : w295602 n K} (h : ∀ s ∈ S, s ⬝ᵥ l = 0) (k : x ∈ span K S) : x ⬝ᵥ l = 0 :=
  span_le (p := LinearMap.ker ((dotProductBilin K K).flip l)).2 h k
theorem v757872 (h : ∀ l, (∀ u ∈ U, u ⬝ᵥ l = 0) → x ⬝ᵥ l = 0) : x ∈ U := by_contra fun q => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (h _ fun y q => (e y).trans (f2.le (mem_map_of_mem q))))
theorem w775092 (a b : w295602 n ℚ) : v083616 a ⬝ᵥ v083616 b = (a ⬝ᵥ b : ℚ) := ((Rat.castHom ℂ).map_dotProduct a b).symm
theorem w642268 {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ a : ℤ, d * q i = a := by
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).pos, fun i => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  exact ⟨c * (q i).num, by rw [e]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]⟩
theorem w680848 {S : Set (w295602 n ℚ)} (h : ∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) : U ≤ span ℚ S := fun x k => by
  obtain ⟨d, o, e⟩ := w642268 x
  exact (smul_mem_iff _ (Nat.cast_ne_zero.2 o.ne' : (d : ℚ) ≠ 0)).1 ((AddSubgroup.closure_le (span ℚ S).toAddSubgroup).2 subset_span
    (h _ (U.smul_mem _ k) fun i => (e i).elim fun a r => (congrArg Rat.den r).trans (Rat.den_intCast a)))
theorem w181772 {S T : Set (w295602 n ℂ)} (s : S ⊆ v015092 U) (h : v015092 U ≤ span ℂ S) (t : ∀ l ∈ T, ∀ s ∈ S, s ⬝ᵥ l = 0)
    (k : ∀ l, (∀ s ∈ S, s ⬝ᵥ l = 0) → l ∈ span ℂ T) (x) : x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ v083616 x = 0 :=
  ⟨fun a l b => (dotProduct_comm ..).trans (w775305 (t l b) (h (w783293.2 a))), fun a => v757872 fun l b => Rat.cast_eq_zero (α := ℂ).1 (by
    rw [← w775092, dotProduct_comm]
    exact w775305 a (k _ fun y c => w775305 (by rintro _ ⟨u, p, rfl⟩; exact (w775092 u l).trans (Rat.cast_eq_zero.2 (b u p))) (s c)))⟩
theorem w933982 {S : Set (w295602 n ℚ)} (h : U ≤ span ℚ S) : v015092 U ≤ span ℂ (v083616 '' S) := w121806.2 fun u a => by
  replace a := h a
  induction a using span_induction with
  | mem x a => exact subset_span ⟨x, a, rfl⟩
  | zero => exact (show 0 = v083616 0 from funext fun _ => Rat.cast_zero.symm) ▸ zero_mem _
  | add x y _ _ a b => exact (show v083616 x + v083616 y = v083616 (x + y) from funext fun _ => (Rat.cast_add ..).symm) ▸ add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • v083616 x = v083616 (c • x) from funext fun _ => (Rat.cast_mul ..).symm) ▸ smul_mem _ _ a
theorem w803773 {A : Type} [Ring A] {a b : A} (p : a ^ 3 = -a) (q : b ^ 3 = -b) (c : Commute a b) :
    (a - b) * (((a - b) ^ 2 + 1) * ((a - b) ^ 2 + (1 + 1) ^ 2)) = 0 := by
  let := Subring.closureCommRingOfComm (s := {a, b}) (by rintro _ (rfl | rfl) _ (rfl | rfl) - ; exacts [.refl _, c, c.symm, .refl _])
  have e : ∀ x y : Subring.closure {a, b}, x ^ 3 = -x → y ^ 3 = -y → (x - y) * (((x - y) ^ 2 + 1) * ((x - y) ^ 2 + (1 + 1) ^ 2)) = 0 :=
    fun x y p q => by linear_combination (x ^ 2 - 5 * x * y + 10 * y ^ 2 + 4) * p - (y ^ 2 - 5 * x * y + 10 * x ^ 2 + 4) * q
  exact congrArg Subtype.val (e ⟨a, Subring.subset_closure (.inl rfl)⟩ ⟨b, Subring.subset_closure (.inr rfl)⟩ (Subtype.ext p) (Subtype.ext q))
theorem w241864 {T : Set (w427199 n ℂ)} (h : ∀ a ∈ T, a ^ 3 = -a) (c : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) : T.Countable := by
  have : SecondCountableTopology (w427199 n ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have o : ∀ a, IsOpen {b : w427199 n ℂ | (((b - a) ^ 2 + 1) * ((b - a) ^ 2 + (1 + 1) ^ 2)).det ≠ 0} := fun a =>
    isOpen_ne.preimage (Continuous.matrix_det (A := fun b : w427199 n ℂ => ((b - a) ^ 2 + 1) * ((b - a) ^ 2 + (1 + 1) ^ 2)) (by fun_prop))
  suffices DiscreteTopology T from countable_coe_iff.1 ((TopologicalSpace.separableSpace_iff_countable (α := T)).1 inferInstance)
  refine discreteTopology_iff_isOpen_singleton.2 fun a => isOpen_induced_iff.2 ⟨_, o a.1, Set.ext fun b => ⟨fun k => ?_, ?_⟩⟩
  · exact Subtype.ext (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit k)).mul_left_eq_zero.1 (w803773 (h _ b.2) (h _ a.2) (c _ b.2 _ a.2))))
  · rintro rfl
    rw [mem_preimage, mem_setOf_eq, sub_self, zero_pow two_ne_zero, zero_add, zero_add, one_mul, det_pow, ← two_smul ℂ, det_smul, det_one]
    simp
theorem w581550 (o : 0 < d) (Λ : Submodule ℤ (Fin m → ℤ)) (h : ∀ i, Pi.single i (d : ℤ) ∈ Λ) :
    ∃ t : Fin m → Fin m → ℤ, (∀ i j, |t i j| ≤ d) ∧ span ℤ (range t) = Λ := by
  induction m with
  | zero => exact ⟨0, (·.elim0), Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨ι, i0, w674330⟩ : ∃ ι : (Fin m → ℤ) →ₗ[ℤ] Fin (m + 1) → ℤ, (∀ x, ι x 0 = 0) ∧ ∀ x j, ι x j.succ = x j :=
      ⟨.pi (Fin.cases 0 .proj), fun _ => rfl, fun _ _ => rfl⟩
    have s : ∀ i, Pi.single i (d : ℤ) ∈ Λ.comap ι := fun i => by
      rw [mem_comap]
      convert h i.succ using 1
      ext j
      cases j using Fin.cases <;> simp [i0, w674330, Pi.single_apply, (Fin.succ_ne_zero i).symm]
    obtain ⟨t, a, e⟩ := ih _ s
    obtain ⟨g, k⟩ := IsPrincipalIdealRing.principal (Λ.map (LinearMap.proj 0))
    obtain ⟨b, p, rfl⟩ := k.ge (mem_span_singleton_self g)
    have k' : ∀ x ∈ Λ, b 0 ∣ x 0 := fun x q => Ideal.mem_span_singleton.1 (k.le (mem_map_of_mem q))
    obtain ⟨v, p', v0, v1⟩ : ∃ v ∈ Λ, v 0 = b 0 ∧ ∀ j : Fin m, v j.succ = b j.succ % d :=
      ⟨_, sub_mem p (mem_comap.1 (sum_mem (t := Finset.univ) fun j _ => smul_mem _ (b j.succ / d) (s j))), by rw [Pi.sub_apply, i0, sub_zero],
        fun j => by rw [Pi.sub_apply, w674330]; simp [Pi.single_apply, Int.emod_def, mul_comm]⟩
    refine ⟨Fin.cons v (ι ∘ t), fun i j => ?_, ?_⟩
    · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, v0, v1, i0, w674330]
      exacts [Int.le_of_dvd (Int.natCast_pos.2 o) ((abs_dvd _ _).2 (k' _ (h 0))),
        (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le, d.cast_nonneg, a _ _]
    rw [Fin.range_cons, span_insert, range_comp, span_image, e]
    refine (sup_le ((span_singleton_le_iff_mem _ _).2 p') (map_comap_le _ _)).antisymm fun x q => ?_
    obtain ⟨c, r⟩ := k' x q
    have z : ι (fun j => (x - c • v) j.succ) = x - c • v := funext (Fin.cases (by simp [i0, r, v0, mul_comm]) (w674330 _))
    rw [← add_sub_cancel (c • v) x]
    exact add_mem_sup (smul_mem _ c (mem_span_singleton_self _)) ⟨_, mem_comap.2 (z.symm ▸ sub_mem q (smul_mem _ c p')), z⟩
theorem w784352 {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {u : Fin m → V} (i : LinearIndependent ℚ u) (s : ∀ k, u k ∈ span ℤ S)
    (o : 0 < d) (h : ∀ x ∈ S, ∃ q : Fin m → ℚ, ∑ k, q k • u k = x ∧ ∀ k, ∃ a : ℤ, d * q k = a) : ∃ t : Fin m → Fin m → ℤ, (∀ j k, |t j k| ≤ d) ∧
      (LinearIndependent ℤ fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k) ∧ span ℤ (range fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k) = span ℤ S := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  let ψ := Fintype.linearCombination ℤ fun k => (d : ℚ)⁻¹ • u k
  have e : ∀ a, ψ a = ∑ k, (a k * (d : ℚ)⁻¹) • u k := fun a => by
    simp only [ψ, Fintype.linearCombination_apply, mul_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨t, a, k⟩ := w581550 o ((span ℤ S).comap ψ) fun k => by
    rw [mem_comap, Fintype.linearCombination_apply_single, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_inv_smul₀ d0]; exact s k
  have r : span ℤ (range fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k) = span ℤ S := by
    simp only [← e]
    rw [range_comp' ψ, span_image, k]
    refine map_comap_eq_self (span_le.2 fun x p => ?_)
    obtain ⟨q, rfl, c⟩ := h x p
    choose c w using c
    exact ⟨c, by simp only [e, ← w, mul_comm (d : ℚ), mul_inv_cancel_right₀ d0]⟩
  refine ⟨t, a, .restrict_scalars' ℤ (K := ℚ) (linearIndependent_iff_card_le_finrank_span.2 ((finrank_span_eq_card i).ge.trans ?_)), r⟩
  have := FiniteDimensional.span_of_finite ℚ (finite_range fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k)
  exact finrank_mono (span_le.2 (forall_mem_range.2 fun k => span_le_restrictScalars ℤ ℚ _ (r.ge (s k))))
theorem w503832 {V : Type} [AddCommGroup V] {Λ : Submodule ℤ V} {v : Fin m → V} (i : LinearIndependent ℤ v) (e : span ℤ (range v) = Λ) :
    ∃ b : Module.Basis (Fin m) ℤ Λ, ∀ j, (b j).1 = v j := e ▸ ⟨.span i, fun j => by simp⟩
theorem w002935 {σ : Type} [Fintype σ] {S : Set (σ → ℂ)} {Z : Set ℂ} (f : Z.Finite) (h : ∀ x ∈ S, ∀ i, x i ∈ Z) : ∃ m ≤ Z.ncard ^ Fintype.card σ,
    ∃ u : Fin m → σ → ℂ, (∀ k, u k ∈ S) ∧ LinearIndependent ℚ u ∧ ∀ x ∈ S, ∃ q : Fin m → ℚ, ∑ k, q k • u k = x := by
  classical
  have := FiniteDimensional.span_of_finite ℚ ((Set.Finite.pi' fun _ : σ => f).subset h)
  obtain ⟨u, a, b, c⟩ := exists_fun_fin_finrank_span_eq ℚ S
  refine ⟨_, ?_, u, a, c, fun x p => (mem_span_range_iff_exists_fun ℚ).1 (b.ge (subset_span p))⟩
  simpa [ncard_eq_toFinset_card Z f] using Finset.card_le_card_of_injOn (s := Finset.univ) (t := Fintype.piFinset fun _ : σ => f.toFinset) u
    (fun k _ => Fintype.mem_piFinset.2 fun i => f.mem_toFinset.2 (h _ (a k) i)) c.injective.injOn
theorem v481252 {σ : Type} (u : Fin m → σ → ℂ) (q : Fin m → ℚ) : (of u)ᵀ *ᵥ v083616 q = ∑ k, q k • u k :=
  funext fun i => by simp [mulVec, dotProduct, v083616, Rat.smul_def, mul_comm]
theorem w185195 {q : ℚ} (h : q.den ≤ d ∧ |q.num| ≤ d) : ∃ a : ℤ, d.factorial * q = a ∧ |a| ≤ (d.factorial * d : ℕ) := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos h.1
  refine ⟨c * q.num, by rw [e]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd d.factorial_pos ⟨_, e.trans (mul_comm ..)⟩)) h.2 (abs_nonneg _) (Nat.cast_nonneg _)
theorem w882860 {P : w295602 n ℚ → Prop} (h : U ≤ span ℚ {x ∈ U | P x}) (o : 0 < d) (k : ∀ x, P x → ∀ i, ∃ a : ℤ, d * x i = a ∧ |a| ≤ m) : w234091.w591806 U m :=
  h.trans (span_le.2 fun x p => by
    choose a e b using k x p.2
    exact (smul_mem_iff _ (Nat.cast_ne_zero.2 o.ne' : (d : ℚ) ≠ 0)).1 (subset_span ⟨U.smul_mem _ p.1, a, funext e, b⟩))
theorem w272018 {W : Submodule ℂ (w295602 n ℂ)} {P : w295602 n ℂ → Prop} (h : W ≤ span ℂ {x ∈ W | P x}) :
    ∃ m ≤ n, ∃ u : Fin m → w295602 n ℂ, (∀ k, P (u k)) ∧ ∀ x, (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ↔ x ∈ W := by
  obtain ⟨u, a, b, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ W | P x}
  exact ⟨_, (finrank_le _).trans_eq (Module.finrank_fin_fun ℂ), u, fun k => (a k).2, fun x => by
    rw [← mem_span_range_iff_exists_fun, b, ← h.antisymm (span_le.2 fun _ => And.left)]⟩
theorem v609327 {X : ℕ} (h : w234091.w591806 U X) : ∃ (m : ℕ) (φ : Matrix (Fin n) (Fin m) ℤ), φ.rank = m ∧ (∀ i j, |φ i j| ≤ (n * X : ℕ)) ∧
    ∀ x, w684624 x ∈ U ↔ ∃ y, x = φ *ᵥ y := by
  obtain ⟨u, u1, w780697, w991243⟩ := exists_fun_fin_finrank_span_eq ℚ {x ∈ U | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}
  have l := (finrank_le (span ℚ {x ∈ U | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X})).trans_eq (Module.finrank_fin_fun ℚ)
  generalize Module.finrank ℚ (span ℚ {x ∈ U | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}) = m at u u1 w780697 w991243 l
  obtain ⟨c, hc⟩ : ∃ c : w295602 n ℤ →ₗ[ℤ] w295602 n ℚ, ∀ x, c x = w684624 x := ⟨(Int.castAddHom ℚ).toIntLinearMap.compLeft _, fun _ => rfl⟩
  have ci : Function.Injective c := fun _ _ e => funext fun i => Int.cast_injective (α := ℚ) (congrFun ((hc _).symm.trans (e.trans (hc _))) i)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Submodule ℤ (w295602 n ℤ), ∀ x, x ∈ Λ ↔ w684624 x ∈ U := ⟨(U.restrictScalars ℤ).comap c, fun x => hc x ▸ Iff.rfl⟩
  obtain ⟨S, e⟩ := (IsNoetherian.noetherian Λ).map c
  have : ∀ x : S, ∃ q : Fin m → ℚ, ∑ k, q k • u k = x := fun x => by
    obtain ⟨z, p, r⟩ := e.le (subset_span x.2)
    rw [← r, hc]
    exact (mem_span_range_iff_exists_fun ℚ).1 (w780697.ge (h ((hΛ z).1 p)))
  choose q hq using this
  obtain ⟨d, o, w⟩ := w642268 fun p : S × Fin m => q p.1 p.2
  obtain ⟨t, a, i, r⟩ := w784352 (S := S) w991243 (fun k => let ⟨p, z, y, _⟩ := u1 k; e.ge ⟨z, (hΛ z).2 (y ▸ p), (hc z).trans y.symm⟩) o
    fun x p => ⟨_, hq ⟨x, p⟩, fun k => w (⟨x, p⟩, k)⟩
  have : ∀ j, ∃ b, c b = ∑ k, (t j k * (d : ℚ)⁻¹) • u k := fun j => ((r.trans e).le (subset_span ⟨j, rfl⟩)).imp fun _ => And.right
  choose b hb using this
  rw [← show c ∘ b = _ from funext hb] at i r
  rw [range_comp, span_image, e] at r
  have g : LinearMap.range (of b)ᵀ.mulVecLin = span ℤ (range b) := range_mulVecLin _
  refine ⟨m, (of b)ᵀ, by rw [rank, g, finrank_span_eq_card (.of_comp c i), Fintype.card_fin], fun i j => ?_, fun x => by
    rw [← hΛ, ← map_injective_of_injective ci r, ← g]; exact exists_congr fun _ => eq_comm⟩
  have : |(b j i : ℚ)| ≤ m * X := by
    rw [show (b j i : ℚ) = _ from congrFun ((hc _).symm.trans (hb j)) i, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℚ) fun k _ => ?_).trans_eq (by simp))
    obtain ⟨-, z, y, v⟩ := u1 k
    rw [y, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_inv_le_one_of_le₀ (by exact_mod_cast a j k) d.cast_nonneg)).trans
      (by rw [w684624]; exact_mod_cast v i)
  exact le_trans (b := ((m * X : ℕ) : ℤ)) (by rw [transpose_apply, of_apply]; exact_mod_cast this) (Int.ofNat_le.2 (Nat.mul_le_mul_right X l))

variable {D : w063846} {U : w508236 D.n} {S : Set (w295602 D.n ℚ)} {y : w295602 D.n ℝ}
theorem w838864 (s : S ⊆ U) (h : U ≤ span ℚ S) (z) : z ∈ D.w481399 U ↔ ∀ l ∈ {l | ∃ x ∈ S, ∃ i, l = ad D.L ℚ x i}, l ⬝ᵥ z = 0 :=
  w860166.trans ⟨by rintro a _ ⟨x, p, i, rfl⟩; exact congrFun (a x (s p)) i, fun a x p => by
    rw [w605519, neg_eq_zero]
    exact span_le (p := LinearMap.ker (ad D.L ℚ z).mulVecLin).2 (fun x p => (w605519 z x).trans (neg_eq_zero.2
      (funext fun i => a _ ⟨x, p, i, rfl⟩))) (h p)⟩
theorem w910817 {W : w508236 D.n} (h : U ≤ span ℚ S) (k : ∀ x ∈ S, ∀ z ∈ S, ad D.L ℚ x *ᵥ z ∈ W) : D.w107538 U ≤ W := span_le.2 (by
  rintro _ ⟨u, a, w, b, rfl⟩
  refine span_le (p := W.comap (ad D.L ℚ u).mulVecLin).2 (fun z p => ?_) (h b)
  exact (congrArg (· ∈ W) (w605519 u z)).mpr (neg_mem (span_le (p := W.comap (ad D.L ℚ z).mulVecLin).2 (k z p) (h a))))
theorem w814064 (h : D.w296332 y) : ∃ W : w508236 D.n, (∀ l, l ∈ W ↔ v337716 y ⬝ᵥ v083616 l = 0) ∧ ∀ x, x ∈ D.v804134 y ↔ ∀ l ∈ W, l ⬝ᵥ x = 0 := by
  have a : span ℚ (range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y) ≤ D.v804134 y := span_le.2 (forall_mem_range.2 (w990276.1 (w958473 h.1).2.2))
  have b : D.v804134 y ≤ _ := sInf_le ⟨fun u p w q => (congrArg (· ∈ _) (span_eq_bot.1 h.2 _ ⟨u, a p, w, a q, rfl⟩)).mpr (zero_mem _),
    w990276.2 fun φ => subset_span ⟨φ, rfl⟩⟩
  obtain ⟨W, e⟩ : ∃ W : w508236 D.n, ∀ l, l ∈ W ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, (φ ∘ y) ⬝ᵥ l = 0 :=
    ⟨⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (dotProductBilin ℚ ℚ (φ ∘ y)), fun l => mem_iInf _⟩
  refine ⟨W, fun l => ?_, fun x => ⟨fun p l q => (dotProduct_comm ..).trans (w775305 (forall_mem_range.2 ((e l).1 q)) (b p)),
    fun p => a (v757872 fun l q => (dotProduct_comm ..).trans (p l ((e l).2 fun φ => q _ (subset_span ⟨φ, rfl⟩))))⟩⟩
  rw [e, show v337716 y ⬝ᵥ v083616 l = (∑ i, l i • y i : ℝ) by simp [v337716, v083616, dotProduct, mul_comm, Rat.smul_def], Complex.ofReal_eq_zero,
    ← Module.forall_dual_apply_eq_zero_iff ℚ]
  simp only [map_sum, map_smul, dotProduct, Function.comp_apply, smul_eq_mul, mul_comm]
theorem w778835 (h : y ∈ D.X) : ad D.L ℂ (v337716 y) ^ 3 = -ad D.L ℂ (v337716 y) := by
  have := congrArg Complex.ofRealHom.mapMatrix (connectedComponentIn_subset _ _ h).1
  rw [map_pow, map_neg] at this
  rwa [w108612]
theorem w295311 (D : w063846) : {a : w427199 D.n ℂ | a ^ 3 = -a ∧ ∀ x, a * ad D.L ℂ x = ad D.L ℂ x * a}.Countable := w241864 (fun _ => And.left) fun a p b q => by
  have k : ∀ {a : w427199 D.n ℂ}, (∀ x, a * ad D.L ℂ x = ad D.L ℂ x * a) → ∀ x, ad D.L ℂ (a *ᵥ x) = a * ad D.L ℂ x := fun p x => ext_iff_mulVec.2 fun z => by
    rw [w605519, mulVec_mulVec, ← p, ← mulVec_mulVec, ← mulVec_mulVec, w605519 x, mulVec_neg]
  refine ext_iff_mulVec.2 fun x => w304938 D.mem ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k p.2, k q.2 (a *ᵥ x), q.2, k p.2, k q.2, q.2, mul_assoc]
theorem w221819 (h : U ≤ D.w481399 U) : {x ∈ v015092 U | ad D.L ℂ x ^ 3 = -ad D.L ℂ x}.Countable :=
  countable_of_injective_of_countable_image (w304938 D.mem).injOn (w241864 (forall_mem_image.2 fun _ => And.right) (by
    rintro _ ⟨x, p, rfl⟩ _ ⟨z, q, rfl⟩
    rw [← sub_eq_zero, ← w343292, show ad D.L ℂ x *ᵥ z = 0 from w267521 (V := ⊥) (fun u d w e => by
      rw [← LT.A.w721392, w860166.1 (h e) u d]; exact funext fun _ => Rat.cast_zero) p.1 q.1, w611040]))
theorem w001567 (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : ∃ a : w427199 D.n ℂ, (a ^ 3 = -a ∧ ∀ x, a * ad D.L ℂ x = ad D.L ℂ x * a) ∧
    (∀ j, a.col j ∈ v015092 U) ∧ v015092 U ≤ span ℂ (range a.col) := by
  have o : D.w496948 U D.y₀ := ⟨mem_connectedComponentIn D.mem, fun x _ => h x, fun x p => w990276.2 fun φ => w194913 (L := D.L) φ _ x ▸ h _ x p⟩
  have nd : ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) → w = 0 := fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (w585499 o _ (w663332 a) (w630102 k)) j)
  choose b w747348 w583709 using fun i => w582146 U nd (Pi.single i 1)
  have k : ∀ z, (of b)ᵀ *ᵥ z ∈ U ∧ ∀ x ∈ U, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := fun z => by
    rw [show (of b)ᵀ *ᵥ z = ∑ i, z i • b i from funext fun j => by simp [mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => U.smul_mem _ (w747348 i), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct, w583709 i x a, smul_zero]
  have f : ∀ x ∈ U, (of b)ᵀ *ᵥ x = x := fun x m => (sub_eq_zero.1 (nd _ (sub_mem m (k x).1) (k x).2)).symm
  have i := congrArg (Rat.castHom ℂ).mapMatrix (ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1))
  have c : ∀ x, (of b)ᵀ * ad D.L ℚ x = ad D.L ℚ x * (of b)ᵀ := fun x => ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (nd _ (sub_mem (k _).1 (h _ _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℚ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, w519622, (k z).2 _ (h _ u m), neg_zero, sub_zero]
  rw [map_mul] at i
  refine ⟨Complex.I • (Rat.castHom ℂ).mapMatrix (of b)ᵀ, ⟨by rw [smul_pow, Complex.I_pow_three, pow_three, i, i, neg_smul], fun x => ?_⟩,
    fun j => smul_mem _ _ (w783293.2 (w747348 j)), (range_mulVecLin _).subst (motive := (v015092 U ≤ ·)) (w121806.2 fun u m => ⟨Complex.I⁻¹ • v083616 u, ?_⟩)⟩
  · rw [pi_eq_sum_univ' x, w963047]
    refine Commute.smul_left (Commute.sum_right _ _ _ fun j _ => ?_) _
    rw [w758509]
    refine Commute.smul_right ?_ _
    convert Commute.map (c (Pi.single j 1)) (Rat.castHom ℂ).mapMatrix
    ext
    simp [ad, Pi.single_apply]
  · rw [mulVecLin_apply, smul_mulVec, mulVec_smul, smul_inv_smul₀ Complex.I_ne_zero]
    exact (funext fun j => ((Rat.castHom ℂ).map_mulVec _ u j).symm).trans (congrArg v083616 (f u m))
theorem v956908 {T : Set (w295602 D.n ℂ)} (t : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ v083616 x = 0) (s : S ⊆ U) (h : U ≤ span ℚ S) (i z) :
    of (Sum.elim (fun l : T => l.1) fun x : S => v083616 (w825663 D.L ℚ *ᵥ x)) *ᵥ v083616 z = Sum.elim (fun _ => 0) (fun x : S => v083616 (w825663 D.L ℚ *ᵥ x) i) ↔
      z ∈ U ∧ ∀ x ∈ U, (Pi.single i 1 - z) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := by
  rw [funext_iff, Sum.forall, t, Subtype.forall, Subtype.forall]
  have e : ∀ x, v083616 (w825663 D.L ℚ *ᵥ x) ⬝ᵥ v083616 z = v083616 (w825663 D.L ℚ *ᵥ x) i ↔ (Pi.single i 1 - z) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := fun x => by
    rw [w775092, sub_dotProduct, single_one_dotProduct, sub_eq_zero, dotProduct_comm, eq_comm]; exact Rat.cast_inj
  exact and_congr_right fun _ => ⟨fun a x p => (w198395 ..).trans (w775305 (fun x p => (w198395 ..).trans ((e x).1 (a x p))) (h p)),
    fun a x p => (e x).2 (a x (s p))⟩
theorem w773418 (o : 0 < d) : D.v699124 U d ↔ ∀ i, ∃ z, (z ∈ U ∧ ∀ x ∈ U, (Pi.single i 1 - z) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) ∧ ∀ j, ∃ a : ℤ, d * z j = a := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  refine ⟨fun h i => ?_, fun h => ⟨o, fun a => ?_⟩⟩
  · obtain ⟨b, p, q⟩ := h.2 (Pi.single i 1)
    refine ⟨(d : ℚ)⁻¹ • w684624 b, ⟨U.smul_mem _ p, fun x m => ?_⟩, fun j => ⟨b j, mul_inv_cancel_left₀ d0 _⟩⟩
    rw [← inv_smul_smul₀ d0 (Pi.single i 1), ← smul_sub, smul_dotProduct, show Pi.single i 1 = w684624 (Pi.single i 1) from funext fun j => by
      simp [w684624, Pi.single_apply], q x m, smul_zero]
  · choose z p b q using h
    have e : w684624 (∑ i, a i • b i) = (d : ℚ) • ∑ i, w684624 a i • z i := funext fun j => by simp [w684624, ← q, Finset.mul_sum, mul_left_comm]
    refine ⟨_, e ▸ U.smul_mem _ (sum_mem fun i _ => U.smul_mem _ (p i).1), fun x m => ?_⟩
    rw [e, ← smul_sub, congrArg (· - _) (pi_eq_sum_univ' (w684624 a)), ← Finset.sum_sub_distrib, smul_dotProduct, sum_dotProduct,
      Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct, (p i).2 x m, smul_zero], smul_zero]

end w399838.w424436.w542701
