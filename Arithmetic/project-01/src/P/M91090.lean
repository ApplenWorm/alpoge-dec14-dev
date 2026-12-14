import P.M93984
import P.M64732
import P.M70847
set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 Matrix

namespace w675311.B
open w022088

theorem w473317 : w639336 → w451000 → w891814 → w869626 → w470504 := by
  intro o el w341874 w302158 N n d p E R J H _ _ _ _ _ _ τ δ G x bs tr ge gt va w097175 hp inj
  classical
  have w384715 := o.w759409
  have cl := o.w658212
  have w553964 := o.w825378
  have w420966 := o.w472916
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap w340002 E).injective
  obtain ⟨_⟩ : Nonempty (Algebra w340002 ℂ) := v602423
  obtain ⟨e⟩ := el N (N - (n + 1)) d J
  obtain ⟨W, all⟩ : ∃ W : Finset (Fin N →₀ ℕ), ∀ h (Q : E → Prop), Q 0 → (∀ u : J × W, Q ((G h u.1).coeff u.2.1)) →
      ∀ j α, Q ((G h j).coeff α) := by
    refine ⟨Finset.univ.biUnion fun u : Option H × J => (G u.1 u.2).support, fun h Q q0 k j α => ?_⟩
    by_cases m : α ∈ (G h j).support
    · exact k (j, ⟨α, Finset.mem_biUnion.2 ⟨(h, j), Finset.mem_univ _, m⟩⟩)
    · rw [notMem_support_iff.1 m]
      exact q0
  have ind : ∀ h (v : Fin p → E), (∀ j α, ∑ a, v a * δ a ((G h j).coeff α) = 0) → v = 0 := fun h v w573381 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation w340002 E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation w340002 E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj h _ fun j α => (ap _).trans (w573381 j α)] at this
    simpa [bs.dual] using this.symm
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', w656176, w650965, w942729, rings⟩ :=
    w302158 N n d p E R J H τ δ G x bs tr ge gt va w097175
  obtain ⟨w819361, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ w340002 E G' w656176 w650965
  obtain ⟨q₀, A', ε, D, z, lc, w511153⟩ := w384715 w340002 E p τ w819361 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation w340002 E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.w643805 w340002 E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : Option H → (Fin p → J × W) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((G j (α b).1).coeff (α b).2.1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, G₀, G₁, P, B, w353366, ring, hT, hδ, w659517, hh, w236842⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (Option H × (Fin p → J × W)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪ w819361)
    (((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union f₇)
  subst w353366
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨t1, t2⟩, w823203⟩, w748634⟩, t8⟩ := hT
  have w592866 := (hh none).2.1
  have w112488 := w553964 w340002 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q')
  obtain ⟨M, M0, w064955, M2⟩ : ∃ M : Option (Fin q₀ ⊕ Option H × Fin e.t × (Fin p → J × W)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, w823203 (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, w748634 ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), w289413 ϑ ν δ₁ G₁ (P none) (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (w236494 (G x.1) (e.φ x.2.1)) = 1 ∧ ∀ j α, (G x.1 j).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((G x.1 j).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) w659517
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, w112488 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' w592866 hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) w659517 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, w064955])
      exact ⟨w, a, 1, w112488 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' w592866 hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := w341874 w340002 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q') u u' θ ϑ ν e
        (G₀ none) (G₀ j) G₁ (P none) (P j) t (M (some (.inr (j, t, α)))) w592866 (hh j).2.1 w942729 (hh j).2.2
      have hc : ∀ i β, (((G₀ j i).coeff β : A) : E) = (G j i).coeff β := fun i β => by
        rw [← (hh j).1]
        exact (coeff_map (A.val : A →+* E) _ _).symm
      have w573381 : ((w236494 (G₀ j) (e.φ t) : A) : E) = w236494 (G j) (e.φ t) := by
        rw [← (hh j).1]
        exact (w171972.w514042 (A.val : A →+* E) _ _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun i' β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc i' β)).mpr (hO.2 i' β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 i' β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc i' β))) :)
      · rw [Subalgebra.coe_pow, w573381, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, w837908, hs⟩ := w420966 w340002 E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ J
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (G₀ none) G₁ (P none) M a b B hp w592866 w236842 fb ⟨none, M0, hQ none⟩
  have w430807 : ∀ i, ((v122109 τ₁ i : A) : E) = v122109 (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, w837908, fun O hO => ⟨?_, fun j w113447 => ?_⟩⟩
  · obtain ⟨μ, u1, w780697, w991243⟩ := w511153 O hO
    obtain ⟨R₁, hR, iR⟩ := v308409 O (of fun b i => D μ b (z μ i) / z μ i) w780697 w991243
    obtain ⟨w456038, w475049⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R₁ * of fun a b => D μ a (τ₁ b), ?_, fun i => v274435 O π _ R₁ _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ w456038 w475049 i I
      simp only [w064955, w430807] at this
      exact this
  · obtain ⟨u1, t, w780697⟩ := (e.good E O _ (w097175 j).1.1).1 w113447
    obtain ⟨α, v1, v2⟩ := w641148 O (fun a (β : J × W) => δ a ((G j β.1).coeff β.2.1)) fun v w573381 =>
      ind j v (all j (fun x => ∑ a, v a * δ a x = 0) (by simp) w573381)
    rw [hL] at v1 v2
    obtain ⟨w456038, w475049⟩ := hQ (some (.inr (j, t, α))) O ⟨w780697, fun i' β => ⟨u1 i' β,
      all j (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 i' β⟩⟩
    refine ⟨fun b => ((α b).1, (α b).2.1), L j α, v1, fun i I => ?_⟩
    have := hs O hO _ w456038 w475049 i I
    simp only [M2, w430807] at this
    exact this

end w675311.B
