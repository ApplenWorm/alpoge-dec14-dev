import P.M17130
import P.M94213
import P.M01083
set_option autoImplicit false

noncomputable section
namespace w810138.w954241
open Matrix Complex Filter Topology w810138.w527224 w810138.w994896 w810138.w047994
open MvPolynomial (eval C X aeval monomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem v565175 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem v144756 (a2 : F.w410957) {K : Subfield ℂ} (hK : Countable K) {c : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K hK
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, u, rfl⟩; exact h σ u))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s1, -, ⟨L, _, l1, w079641⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s1 i), h _ (s1 j)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 (w079641 0 1)
  exact (e.trans (div_one c)).subst (motive := (· ∈ K)) y.2

theorem w264043 (a2 : F.w410957) : w721935 := by
  classical
  intro A κ _ Y θ K hK H k P
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with | _ n ih =>
  intro h z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ P.support → R.support ⊆ P.support → m ∈ P.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ P.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((MvPolynomial.support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  have hs : ∀ {Q : MvPolynomial κ ℂ} (c : ℂ), Q.IsHomogeneous k → (c • Q).IsHomogeneous k := fun c =>
    (MvPolynomial.homogeneousSubmodule κ ℂ k).smul_mem c
  obtain rfl | ne := eq_or_ne P 0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ne
  obtain ⟨Q, w087246, w105579, w358612, w862949, w343697⟩ : ∃ Q : MvPolynomial κ ℂ, P.coeff m • Q = P ∧ Q.coeff m = 1 ∧ Q.support ⊆ P.support ∧
      Q.IsHomogeneous k ∧ ∀ τ ∈ Y, eval (θ τ) Q = 0 := ⟨(P.coeff m)⁻¹ • P, smul_inv_smul₀ hm P, by simp [hm],
    MvPolynomial.support_smul, hs _ h, fun τ a => by simp [z τ a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → MvPolynomial.map σ.toRingHom Q - Q = 0
  · exact w087246 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w862949, fun m => v144756 a2 hK fun σ a =>
      (MvPolynomial.coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ a))), w343697⟩)
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((MvPolynomial.support_map_subset σ.toRingHom Q).trans w358612) w358612 (MvPolynomial.mem_support_iff.2 hm)
    (by simp [MvPolynomial.coeff_map, w105579])
  have r2 := (w862949.map σ.toRingHom).sub w862949
  have w080042 : ∀ τ ∈ Y, eval (θ τ) (MvPolynomial.map σ.toRingHom Q - Q) = 0 := fun τ b => by
    obtain ⟨p, -, u, s, v, w⟩ := H σ.symm (fun y x => σ.symm_apply_eq.2 (a y x).symm) τ b
    have := w343697 p u
    rw [w, v565175 w862949, mul_eq_zero, or_iff_right (pow_ne_zero k v)] at this
    rw [map_sub, w343697 τ b, sub_zero, ← map_zero σ.toRingHom, ← this, MvPolynomial.map_eval]
    congr 2; funext i; simp
  generalize MvPolynomial.map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := MvPolynomial.ne_zero_iff.1 c
  rw [← sub_add_cancel P ((P.coeff j / R.coeff j) • R)]
  exact add_mem (ih _ (Finset.card_lt_card (lt subset_rfl (MvPolynomial.support_smul.trans r1.1)
    (r1.1 (MvPolynomial.mem_support_iff.2 hj)) (by simp [hj]))) _ rfl (h.sub (hs _ r2)) fun τ b => by simp [z τ b, w080042 τ b])
    (Submodule.smul_mem _ _ (ih _ (Finset.card_lt_card r1) R rfl r2 w080042))

theorem w118667 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← w228187, Int.cast_natCast]
theorem w317357 {M : ℕ} : w882505 M = ex (1 / (8 * M ^ 2)) ^ 4 := by
  rw [w882505, w118667]; congr 1; push_cast; ring

theorem w099309 (dq : w721935) (t0 : w744651) : w666396 := by
  rintro g M ⟨-, ⟨𝒯, ⟨M0, -, -, c, -, -, -, -, -, -, B⟩, hT⟩, g1, -⟩ c₀
  have hz := w317357 (M := M)
  generalize ex (1 / (8 * M ^ 2)) = ζ at *
  let φ : MvPolynomial (Option (w529675 g M)) ℤ →+* MvPolynomial (w529675 g M) ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (w529675 g M) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (w529675 g M) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ w499241 g | w814753 M τ c₀ ≠ 0}, RingHom.ker ((eval (v455516 M c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → eval (v455516 M c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ⟨T, t1, t2⟩ => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → eval (v455516 M c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have w295574 : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (w295574 c₀) (one_mem _)) fun τ _ b => by simp [v455516, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x ⟨T, (hT T).2 t1, Finset.prod_ne_zero_iff.2 t2⟩ fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (w499241 g) (w814753 M) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          ((t0 g M M0 g1).1 σ (by rw [hz, map_pow, u ζ (Subfield.subset_closure rfl)]) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨w087246, w105579, w358612⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, w573381, w⟩ := Subfield.mem_closure_iff.1 (w105579 m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v w573381, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (w295574 i) _)
    obtain ⟨b, w277002, -, w747348⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, w277002, w747348, w583709⟩ =>
        ⟨a * b, mul_ne_zero a0 w277002, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem w747348 a1, add_mem (mul_mem w747348 a2) (mul_mem a1 w583709)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at w747348
    have := hx _ w747348 fun τ a _ => by
      rw [map_mul, show v455516 M c₀ τ = (w814753 M τ c₀)⁻¹ • w814753 M τ from funext fun _ => div_eq_inv_mul _ _, v565175 w087246,
        w358612 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left w277002
  replace one : s * w814753 M τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [v455516, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem w199050 {N : ℕ} {A : v460876 g ℤ} (h : w217070 N A 1) (a : v574918 g) : ∃ n, A *ᵥ a = a + (N : ℤ) • n := by
  choose B hB using h
  exact ⟨of B *ᵥ a, by rw [← smul_mulVec, ← show A - 1 = (N : ℤ) • of B from Matrix.ext hB, sub_mulVec, one_mulVec]; abel⟩
theorem w579209 (τ : w300491 g) (a n : v574918 g) {N : ℕ} (h : 0 < N) : (w456816 τ fun i => ((a + ((2 * N : ℕ) : ℤ) • n) i : ℚ) / N) =
    ex (v657442 n a / N) * w456816 τ fun i => (a i : ℚ) / N := by
  have := w524863 τ a ((2 : ℤ) • n) (Int.natCast_ne_zero.2 h.ne')
  rw [smul_smul, Int.cast_natCast, mul_comm (N : ℤ)] at this
  refine this.trans (congrArg (· * _) (w001669 (2 * v458770 n) ?_))
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  simp only [v458770, v657442, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 : ℤ) _ 2, ← Finset.mul_sum]
  push_cast; field_simp; ring
def w151872 {M : ℕ} (c : w529675 g M) : v574918 g := fun i => ((c i : ℕ) : ℤ)
theorem w243383 {M : ℕ} (τ : w300491 g) (c : w529675 g M) : w814753 M τ c = w456816 τ fun i => (w151872 c i : ℚ) / M := by simp [w814753, w151872]
theorem w514522 (l : ℕ) (τ : w300491 g) (a : v574918 g) : w259060 (2 * l) τ a = w456816 τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  rw [w259060]; congr 1; funext i; push_cast; ring

theorem w954277 (w079641 : v972529) (w969539 : w347176) : w334258 := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, g1, -⟩ σ c₀ τ hτ τ' hτ' h0 hz hr
  have ⟨M0, w882884, _, c, _, _, _, _, _, _, B⟩ := lv
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u, mk, k, w456038, w475049⟩ := g1 σ τ hτ
  obtain ⟨r, w303567⟩ := w623490 (w475049.symm.trans (show σ (w882505 M) = w882505 M by rw [w317357, map_pow, hz]))
  have w824431 : k - 1 = (2 * M ^ 2 : ℕ) * r := by
    apply Int.cast_injective (α := ℂ); push_cast; field_simp at w303567; linear_combination w303567
  have w144888 : w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [w456038]; rintro (i | i) (j | j) <;> simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> (try split_ifs) <;> simp_all
  obtain ⟨κ, w269957, hκ⟩ := mk.val
  have n1 : ∀ c, σ (w814753 M τ c) = κ * w814753 M τ₁ c := fun c => by
    obtain ⟨n, hn⟩ := w199050 w144888 (w151872 c)
    rw [w243383, hκ M _ p2 dvd_rfl, hn, show ((2 * M ^ 2 : ℕ) : ℤ) = (2 * M : ℕ) * M by push_cast; ring, mul_smul,
      w579209 _ _ _ M0, ← w243383, v657442, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ w229605,
      w158689, one_mul]
  have w617143 : w814753 M τ₁ c₀ ≠ 0 := right_ne_zero_of_mul (n1 c₀ ▸ (map_ne_zero σ).2 h0)
  have w020316 : w814753 M τ' c₀ ≠ 0 := fun z => by simpa [v455516, h0, z] using hr c₀
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ₁ mk.tgt τ' hτ' ⟨_, div_ne_zero w020316 w617143, funext fun c => by
    have := hr c
    rw [v455516, v455516, map_div₀, n1, n1, mul_div_mul_left _ _ w269957] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ w020316]⟩
  obtain ⟨ε, e1, e2⟩ := w739925 w079641 γ (B.w602365 γ hγ)
  rw [← e2 _ mk.tgt] at w020316 ⊢
  have w066881 := w813195 w969539 mk ε (.inl (w628060 (w882884.mul_left 2) e1))
  have d : 2 * M ∣ 2 * M ^ 2 := mul_dvd_mul_left 2 (dvd_pow_self M two_ne_zero)
  have c2 : w217070 (2 * M) (ε.1 * u (2 * M ^ 2)) 1 := mul_one (1 : v460876 g ℤ) ▸ w904567 e1 (w628060 d w144888)
  refine ⟨_, w066881, w944662 (w066881.w555095 _ _ p2 d) c2, ?_⟩
  obtain ⟨κ, w269957, hκ⟩ := w066881.val
  obtain ⟨n, hn⟩ := w199050 c2 (w151872 c₀)
  obtain ⟨k, s, hk⟩ : ∃ (k : ℕ) (s : ℤ), k + v657442 n (w151872 c₀) = M * s := ⟨(-v657442 n (w151872 c₀) % M).toNat, -(-v657442 n (w151872 c₀) / M), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  refine ⟨8 * M * k, fun l N w314287 hN a => ?_⟩
  rw [v482476, v482476, map_div₀, w514522, w514522, hκ _ N w314287 (by convert hN using 1; ring), w243383 τ, hκ M _ p2 dvd_rfl, hn,
    w579209 _ _ _ M0, ← w243383, mul_div_mul_left _ _ w269957, div_mul_eq_div_div_swap, div_eq_iff (w714227 _), mul_right_comm,
    w118667, ← w958366, w001669 (b := 0) s, w287139, one_mul]
  have := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at this ⊢
  field_simp
  linear_combination this

theorem w802625 (m : w468798.w964836) : w193751 := fun g y => (m g y).1.1

end w810138.w954241
