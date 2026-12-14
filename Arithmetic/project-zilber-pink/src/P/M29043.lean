import P.M39408

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w448063
open Matrix NormedSpace v747052 w581521.L w581521.w240050.w620167 Module
open W (w039537 w093127 w137743 v699051 w997872 Pair w748115 w213904)
open w926680 (w770535 w704127)
open w926680.A
open w002806 (w595371 w458773 w517429 v642264 w731930 w193770 w757506)

section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (w427199 m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] w427199 m ℚ) (a P : w427199 m ℝ) {x : w427199 m₀ ℝ} {y : w427199 m ℝ}
theorem w044465 {n : ℕ} {y : w427199 n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, y.map φ = 0) : y = 0 := w002806.w663472 ⊥ fun φ => by rw [h φ]; exact map_zero (w002806.w626589 ℝ)
theorem v784864 {π : Matrix (Fin m) (Fin m₀) ℝ} {s : Matrix (Fin m₀) (Fin m) ℝ} {ε t g g' : w427199 m ℝ} {t₀ g₀ g₀' : w427199 m₀ ℝ} (w603763 : π * s = ε)
    (w302158 : s * ε = s) (c₁ : t * ε = ε * t) (c : t * π = π * t₀) (c₀ : t₀ * (s * π) = s * π * t₀) (a1 : s * g = g₀ * s)
    (a2 : g₀ * (1 - s * π) = 1 - s * π) (i : g * g' = 1) (i₀ : g₀' * g₀ = 1) : g₀ * t₀ * g₀' - t₀ = s * (g * t * g' - t) * π := by
  have st : s * t = t₀ * s := (show _ = s * (t * (π * s)) by rw [w603763, c₁, ← Matrix.mul_assoc, w302158]).trans (by
    rw [← Matrix.mul_assoc t, c, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c₀, Matrix.mul_assoc, Matrix.mul_assoc, w603763, w302158])
  have w747348 : g₀' * s = s * g' := (show _ = g₀' * (s * g * g') by rw [Matrix.mul_assoc s, i, Matrix.mul_one]).trans (by
    rw [a1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i₀, Matrix.one_mul])
  have w583709 : g₀' * (1 - s * π) = 1 - s * π := (congrArg (g₀' * ·) a2).symm.trans (by rw [← mul_assoc, i₀, one_mul])
  have w462446 : t₀ * (1 - s * π) = (1 - s * π) * t₀ := by rw [mul_sub, sub_mul, c₀, mul_one, one_mul]
  have w810668 : s * (g * t * g' - t) = (g₀ * t₀ * g₀' - t₀) * s := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc s, ← Matrix.mul_assoc s, a1, Matrix.mul_assoc g₀ s, st, Matrix.mul_assoc _ g₀', w747348]
    simp only [Matrix.mul_assoc]
  rw [w810668, Matrix.mul_assoc _ s, ← sub_eq_zero, ← mul_one_sub, sub_mul, mul_assoc, w583709, mul_assoc, w462446, ← mul_assoc, a2, sub_self]
def w265480 : Subalgebra ℝ (w427199 m₀ ℝ × w427199 m ℝ) := Algebra.adjoin ℝ (MonoidHom.mrange ((w735801.comp 𝔅.val).prod (w735801.comp κ)))
theorem w349639 (b : 𝔅) : (w093127 b.1, w093127 (κ b)) ∈ w265480 κ := Algebra.subset_adjoin ⟨b, rfl⟩
variable {κ a P}
theorem w589430 {w} (h : w ∈ w265480 κ) : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∃ b : 𝔅, b.1 = w.1.map φ ∧ κ b = w.2.map φ := by
  replace h : w ∈ (w265480 κ).toSubmodule := h
  rw [w265480, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    have : ∀ (φ : ℝ →ₗ[ℚ] ℚ) {n} (c : w427199 n ℚ), φ 1 • c = (w735801 c).map φ := fun φ _ c => Matrix.ext fun i j =>
      (mul_comm _ _).trans ((w002806.pm φ 1 (c i j)).symm.trans (congrArg φ (mul_one _)))
    exact fun φ => ⟨φ 1 • b, this φ _, (map_smul κ _ b).trans (this φ _)⟩
  | zero => exact fun φ => ⟨0, (Matrix.map_zero _ φ.map_zero).symm, (map_zero κ).trans (Matrix.map_zero _ φ.map_zero).symm⟩
  | add _ _ _ _ u v => exact fun φ => let ⟨b, p, q⟩ := u φ; let ⟨b', p', q'⟩ := v φ
      ⟨b + b', (congrArg₂ (· + ·) p p').trans (Matrix.map_add _ φ.map_add _ _).symm,
        (map_add κ b b').trans ((congrArg₂ (· + ·) q q').trans (Matrix.map_add _ φ.map_add _ _).symm)⟩
  | smul c _ _ u => exact fun φ => u (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem w964927 (h : (0, y) ∈ w265480 κ) : y = 0 := w044465 fun φ => let ⟨b, p, q⟩ := w589430 h φ
  q.symm.trans ((congrArg κ (Subtype.ext (p.trans (Matrix.map_zero _ φ.map_zero)))).trans (map_zero κ))
theorem w466787 {a₀ : w427199 m₀ ℚ} {a : w427199 m ℚ} (c₀ : ∀ b : 𝔅, b.1 * a₀ = a₀ * b.1) (c : ∀ b, κ b * a = a * κ b) (h : (x, y) ∈ w265480 κ) :
    Commute (w093127 a₀) x ∧ Commute (w093127 a) y := Prod.mk.inj (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := (w093127 a₀, w093127 a)) h (by
  rintro _ ⟨b, rfl⟩
  exact Prod.ext (Commute.map (c₀ b).symm w735801) (Commute.map (c b).symm w735801)))
variable (κ P) in
def w141995 (c : ∀ w ∈ w265480 κ, Commute P w.2) : Subalgebra ℝ (w427199 m₀ ℝ × w427199 m ℝ) where
  carrier := {w | ∃ y, (w.1, y) ∈ w265480 κ ∧ P * w.2 = P * y}
  mul_mem' := fun ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨y * y', mul_mem p p', by
    rw [Prod.snd_mul, ← mul_assoc, q, (c _ p).eq, mul_assoc, q', ← mul_assoc, ← (c _ p).eq, mul_assoc]⟩
  add_mem' := fun ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨y + y', add_mem p p', by rw [Prod.snd_add, mul_add, mul_add, q, q']⟩
  algebraMap_mem' r := ⟨_, algebraMap_mem _ r, rfl⟩
theorem w785253 {c y'} (h : (x, y) ∈ w141995 κ P c) (h' : (x, y') ∈ w141995 κ P c) : P * y = P * y' := by
  obtain ⟨w, p, q⟩ := sub_mem h h'
  rw [Prod.fst_sub, sub_self] at p
  rwa [w964927 p, mul_zero, Prod.snd_sub, mul_sub, sub_eq_zero] at q
end

variable {D : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ} {y : w295602 D.n ℝ}
theorem v343061 {X q} (r : w765278 ρ ψ a z y t e X q) {P f H : w427199 m ℝ} (w717005 : P ∈ Algebra.adjoin ℝ {w093127 a}) (P0 : P ≠ 0) (cf : Commute (w093127 a) f)
    (cH : H * w093127 a = w093127 a * H) (i : H⁻¹ * H = 1) (k : ∀ b, Commute (w093127 a) b → ∃ c ∈ Algebra.adjoin ℝ {w093127 a}, P * (f * b * f) = P * (c * f))
    {W : Submodule ℚ (w295602 m ℚ)} (h : ∀ v ∈ W, (P * f) *ᵥ H⁻¹ *ᵥ w729349 v = P *ᵥ H⁻¹ *ᵥ w729349 v) : finrank ℚ W ≤ (minpoly ℚ a).natDegree := by
  obtain rfl | n := eq_or_ne W ⊥
  · exact (finrank_bot ℚ _).trans_le (Nat.zero_le _)
  obtain ⟨v, mv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt w044465 P0)
  have u := w397363 r.pair.1.cm.2.2.2.1 (w002806.w025394 φ w717005) hφ
  have all := (w555515 r.pair.1 r.pair.2.2 r.w051283 ((Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip v)) (by
      rintro _ ⟨b, c, rfl⟩
      exact ⟨a * b, Subalgebra.mul_mem _ (by rintro _ rfl; rfl) c, (mulVec_mulVec v a b).symm⟩) (by
      rintro j _ ⟨b, c, rfl⟩
      exact ⟨ρ j * b, Subalgebra.mul_mem _ (by rintro _ rfl; exact (r.pair.1.lie j j).2.2) c, (mulVec_mulVec v _ b).symm⟩)).resolve_left
    fun z => v0 ((one_mulVec v).symm.trans (z.le ⟨1, Subalgebra.one_mem _, rfl⟩))
  refine (Submodule.equivMapOfInjective (P.map φ).mulVecLin (mulVec_injective_of_isUnit u) W).finrank_eq.trans_le (w002806.w151758 (w := v) ?_)
  rintro _ ⟨w, w383109, rfl⟩
  obtain ⟨b, w246440, rfl⟩ := all.ge (Submodule.mem_top (x := w))
  have c' := w665366 i cH
  have w156478 : Commute (w093127 a) (H⁻¹ * w093127 b * H) := (Commute.mul_right c'.symm (Commute.map (w246440 a rfl) w735801)).mul_right cH.symm
  obtain ⟨c, w871141, e⟩ := k _ w156478
  have w165243 : ∀ Y : w427199 m ℝ, ∀ v, φ ∘ (Y *ᵥ w729349 v) = Y.map φ *ᵥ v := fun Y v => funext fun j => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, w729349, mul_comm (Y _ _), w002806.pm, map_apply, mul_comm (φ _)]
  refine ⟨(c * P).map φ, w002806.w025394 φ (mul_mem w871141 w717005), (w165243 _ v).symm.trans (Eq.trans (congrArg (φ ∘ ·) ?_) (w165243 P _))⟩
  refine mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i) ?_
  have h₁ := h v mv
  have h₂ := h _ w383109
  change (P * f) *ᵥ H⁻¹ *ᵥ w729349 (b *ᵥ v) = P *ᵥ H⁻¹ *ᵥ w729349 (b *ᵥ v) at h₂
  change H⁻¹ *ᵥ _ = H⁻¹ *ᵥ P *ᵥ w729349 (b *ᵥ v)
  rw [mulVec_mulVec, mulVec_mulVec, w542506 c' w717005, w542506 c' (mul_mem w871141 w717005), ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← h₁, ← h₂,
    mulVec_mulVec _ c, ← mul_assoc, w542506 (w542506 rfl w871141).symm w717005, mul_assoc, ← e, ← mul_assoc, ← w542506 (cf.mul_right w156478).symm w717005,
    mul_assoc, ← mulVec_mulVec, h₁, mulVec_mulVec _ _ P, w542506 (cf.mul_right w156478).symm w717005, ← w506176]
  simp only [mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 i, mul_one]; rfl

theorem w336303 (pos : w184742) : w001044 := fun D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ d => by
  obtain ⟨p, mp, p0, pp, η, w512593, hη⟩ := v929462 d
  refine ⟨η, w512593, fun D ι X t m ρ ψ a z e q w910061 ex r ⟨κ, w265582, _⟩ B T α l e' x hα ⟨_, _, h, w005041, w292208⟩ => ?_⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => w466787 (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (w265582 b).1
  have on : ∀ x, Commute (w093127 a₀) x → ∃ y, (x, y) ∈ w265480 κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (w265480 κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, w349639 κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (w130462 q₀ k₀ d.w051283 c.symm)
    exact ⟨_, u⟩
  have w138154 : ∀ c ∈ Algebra.adjoin ℝ {w093127 a₀}, ∃ c' ∈ Algebra.adjoin ℝ {w093127 a}, (c, c') ∈ w265480 κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (w002806.w189860 ((w265582 ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), w757506 (w349639 κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (w093127 (e₀ i), w093127 (e i)) ∈ w265480 κ := fun i => by
    obtain ⟨w, u⟩ := on _ (w986238 q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := w589430 u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (w265582 b).2.2.2.1 i this ▸ w349639 κ b
  have w490911 : ∀ u, (v647467 ρ₀ u, v647467 ρ (w343542 ι *ᵥ u)) ∈ w265480 κ := fun u => by
    rw [show v647467 ρ (w343542 ι *ᵥ u) = _ from w002806.w326904 ρ (w343542 ι) u, v647467, prod_mk_sum]
    exact sum_mem fun j _ => (w265480 κ).smul_mem (x := (_, _)) (by
      have := w349639 κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(w265582 _).2.2.1 j rfl, w894227] at this) _
  obtain ⟨p', w684688, gp⟩ := w138154 p mp
  have w296076 : p' * p' = p' := sub_eq_zero.1 (w964927 (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, w117776, hY, P0⟩ : ∃ ε Y, v139598 D ε ∧ Y ∈ Algebra.adjoin ℝ {w093127 a} ∧ (∀ u, v647467 ρ (ε *ᵥ u) = Y * v647467 ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := w686778 D
    obtain ⟨-, -, -, ht⟩ := w002806.hat (R := ℝ) q₁
    choose Y w117776 hY using fun j => ht (ε j) (E.w344946.w327887.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := w002806.w181772 q₁ r.pair.2.2 r.w051283 r.cut.1.1
    obtain rfl : p' = 0 := w002806.w774360 hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (w002806.w301901 (w117776 j)) (hY j), zero_mul]
    refine p0 (w044465 fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := w589430 gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ w397363 q₀.cm.2.2.2.1 (w002806.w025394 φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := w404988 w910061 pm
  have w717005 := mul_mem w684688 w117776
  let 𝓡 := w141995 κ (p' * Y) fun w u => (w542506 (gc u).2.symm w717005).symm
  have le : ∀ {w}, w ∈ w265480 κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← w542506 (w542506 rfl w684688).symm w117776, ← mul_assoc, w296076]⟩
  have r2 : ∀ x, (v647467 ρ₀ (s *ᵥ x), v647467 ρ x) ∈ 𝓡 := fun x => ⟨_, w490911 _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.w603763]⟩
  have all := v777704 (D := D) (P := fun g => ∃ g₀ ∈ w997872 D₀, ∃ A₀ A, Lift ρ₀ w652736 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * w343542 ι)) = 1 - s * (ε * w343542 ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, w428869, 1, 1, v653947, v653947, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, w560602⟩ => ⟨_, w745806 (w535715 _) m₀, _, _, v438869 (w029953 q₀ (s *ᵥ x)) u₀, v438869 (w029953 q₁ x) u,
      mul_mem (w193770 (S := w731930 s) (w423467 pm S x)) (show (g₀, g) ∈ w731930 s from a1), by
      have := w193770 (S := w731930 (1 - s * (ε * w343542 ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, w421714 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (w193770 (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem w560602 (w193770 (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := w141235 q₁ h w005041
  have w894435 := fun i => w745806 (w167517 w005041) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 w560602 using fun i => all _ (w894435 i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : w063846} {ω} {t : w427199 D.n ℚ}, w823596 D ω → (∀ ω ∈ w137743 D, ω * t = t * ω) → w093127 t * ω = ω * w093127 t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {w093127 _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm w735801) (w765029 c) _ rfl
    rw [v784864 S.w603763 S.w302158 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((w932100 (t i) ι).symm.trans ((congrArg w343542 (ex i).1).trans (w932100 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (v562041 (w894435 i)).1 (v562041 (m₀ i)).2]
    refine w346028 pm S d.cut.w996675.2.2.2 r.cut.2.1 w512593.le (fun v => ?_) v
    rw [← w715945 w005041, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show w093127 (l i) * w093127 (α i) = w093127 (α i) * w093127 (t i) from
      (map_mul w735801 _ _).symm.trans ((congrArg w735801 (hα i).2.1).trans (map_mul w735801 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (w239370 w005041).1.1]
    simpa only [← mul_assoc, (v562041 w005041).1, one_mul, mul_assoc _ (w093127 (α i)), (v562041 (hα i).1.2.1).1, mul_one] using w292208 i v⟩
  clear hη w292208 all ex w910061 w265582
  have w879939 := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (w986238 q₀ i)).mul_left (w978337 q₀ (m₀ i) (u₀ i)).2.1).symm
  have w277091 := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (w560602 i)
  have w239445 : ∀ i, A i * w093127 (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * w093127 (e' i) := fun i => by
    obtain ⟨C, w259060, c⟩ := (hα i).2.2
    have v := v438869 (w978337 q₁ (w894435 i) (u i)) (v438869 (w978337 q₁ w005041 uH) w259060)
    rw [(v562041 (w894435 i)).2] at v
    have := w542506 (w986238 q₁ i) (w433392 r.w051283 v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (w890894 q₁ w259060).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (w890894 q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := w578717 (Q := w093127 w652736 * w961203 ρ₀ z₀ y₀) (a := w093127 a₀) k₀ (by
      rw [← mul_assoc, w161975 q₀, neg_mul, mul_assoc, (w175835 q₀ (.refl _) (w220290 q₀ y₀).symm).eq, mul_assoc])
    ((w397363 q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map w735801) (w879939 1) ((w879939 0).mul_right (w542506 rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← w542506 (w879939 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, w797414 q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := w785253 (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (w277091 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (w277091 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * w093127 (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * w093127 (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have w487898 := w890894 q₁ uH
  clear w277091 w879939 rk a1 a2 a3 w560602 u₀ m₀ ge w490911 hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm w894435
  rw [w517429 (e' 1) (e' 0)]
  refine Nat.add_le_add_left (v343061 r w717005 P0 (gc g₃).2 uH.2.1 w487898.1 (fun b w246440 => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (w427199 m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {w093127 a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (w093127 a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, w542506 w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := w130462 q₁ r.pair.2.2 r.w051283 w246440.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {w093127 a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, w871141, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, w220290 q₁ _, ((one_mul _).trans (w126567 j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := w138154 c₀ m₀
    have := w785253 (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have w593578 := w542506 (w542506 rfl w717005).symm w871141
    refine ⟨c * c', Subalgebra.mul_mem _ w871141 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', w542506 (gc g₃).2.symm w871141, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, w593578, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (w458773 (w823840 ((map_mul w735801 _ _).trans ((IsUnit.of_mul_eq_one _ w487898.1).mul_left_cancel (by
    rw [← mul_assoc, ← w364151, ← w239445, mul_assoc, ← w239445, ← mul_assoc, w797414 q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * w093127 (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ w729349 v = H⁻¹ *ᵥ w729349 (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, w239445, ← mulVec_mulVec, ← w506176]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ w729349 v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show w729349 (0 : w295602 m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end w581521.w569026.w448063
