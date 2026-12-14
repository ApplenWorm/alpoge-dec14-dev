import P.M18148
import P.M65672
import P.M70847
set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 Matrix
open w341306.w973823 (w061649)

namespace w675311
namespace w022088
variable {k E : Type} [Field k] [Field E] [Algebra k E] {s N n d p a b : ℕ}

theorem w204705 {J : Type} {G : J → v288669 N E} (h : w128340 n d a b G) : w128340 n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by rw [zero_mul]; exact isHomogeneous_one _ _, fun k _ φ x x0 hx => ?_⟩
  obtain ⟨w, c, li, sp, -⟩ := h3 k φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun l S => by simp⟩

theorem w763412 (g : Matrix (Fin N) (Fin N) E) : w547636 g (0 : w572068 s N E) = 0 := map_zero (aeval _)

attribute [local irreducible] w141595 w547636 w770926

theorem all {G : w572068 s N E} (hG : w294144 d G) (Q : E → Prop) (q0 : Q 0) (h : ∀ α : w141595 s N d, Q (G.coeff α.1)) (α) :
    Q (G.coeff α) := by
  by_cases m : α ∈ w141595 s N d
  · exact h ⟨α, m⟩
  · rw [notMem_support_iff.1 fun h' => m (hG h')]
    exact q0

theorem v777704 (w582664 : w800738) {τ : Fin p → E} {δ : Fin p → Derivation k E E} (bs : v696127 τ δ) {F : w572068 s N E}
    (inj : ∀ (D : Derivation k E E) Y, w814801 D F = w393319 Y F → D = 0) (g : GL (Fin N) E) (v : Fin p → E)
    (w573381 : ∀ α, ∑ a, v a * δ a ((w547636 g.val F).coeff α) = 0) : v = 0 := by
  have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
    have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
    exact (congrFun this x).trans (Finset.sum_apply _ _ _)
  generalize (∑ a, v a • δ a : Derivation k E E) = D at ap
  obtain ⟨c1, -, -, c2⟩ := (w582664 s N E (w547636 g.val F)).2.2.2.2.2.2.2.2.2 k D
  have z : w814801 D (w547636 g.val F) = 0 := MvPolynomial.ext _ _ fun α => (c1 α).trans ((ap _).trans (w573381 α))
  have e := c2 g⁻¹
  rw [z, w763412, zero_add, (w582664 s N E F).2.1, Units.mul_inv, (w582664 s N E F).1] at e
  funext b
  have := ap (τ b)
  rw [inj _ _ e] at this
  simpa [bs.dual] using this.symm

end w022088
open w022088
attribute [local irreducible] w141595 w547636 w770926

theorem w682875 : v119115 → w329409 → w637022 → w766147 → w062374 → w755805 → w613649 → w565689 := by
  intro o w384715 w302158 cl w553964 w341874 w420966 s N n d a₀ b₀ p E _ _ τ δ F a0 w277002 bs w281695 inj J _ h hp
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap w340002 E).injective
  obtain ⟨_⟩ : Nonempty (Algebra w340002 ℂ) := v602423
  have := Fintype.ofFinite J
  have w582664 := o.w547636
  obtain ⟨e⟩ := o.w561891 s N (N - (n + 1)) d
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', w656176, w650965, rings⟩ := w302158 s N n d a₀ b₀ p E τ δ F a0 w277002 bs w281695 inj
  obtain ⟨w819361, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ w340002 E G' w656176 w650965
  have gj := fun j => (((o.w149801 s N n d a₀ b₀ E F).1 w281695).1 (h j)).1
  choose T f hT' using fun j => o.w780749 N n d 0 0 E _ _ (w204705 (gj j).nice.1)
  obtain ⟨q₀, A', ε, D, z, lc, w511153⟩ := w384715 w340002 E p τ w819361 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation w340002 E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.w643805 w340002 E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : J → (Fin p → w141595 s N d) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((w547636 (h j).val F).coeff (α b).1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, F₁, G₁, P, B, w353366, ring, hT, hδ, w772004, w659517, w592866, w236842⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (J × (Fin p → w141595 s N d)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ w819361 ∪ ⋃ j, T j)
    ((((((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union f₇).union (Set.finite_iUnion f))
  subst w353366
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, w823203⟩, w748634⟩, w673434⟩, w105799⟩, t8⟩, t10⟩ := hT
  have hF' : w294144 d F₁ := fun α hα => w281695.w248965 (by
    rwa [← w772004, support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective])
  choose h' w766643 using fun j => w061649 A (h j) (fun a b => w673434 (j, a, b)) fun a b => w105799 (j, a, b)
  have em : ∀ j, MvPolynomial.map (A.val : A →+* E) (w547636 (h' j).val F₁) = w547636 (h j).val F := fun j => by
    rw [((w582664 s N A F₁).2.2.2.2.2.1 E _).1, w766643, w772004]
  have w112488 := w553964 w340002 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ (v167553 s N d) (Fin q')
  obtain ⟨M, M0, w064955, M2⟩ : ∃ M : Option (Fin q₀ ⊕ J × Fin e.t × (Fin p → w141595 s N d)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, w823203 (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, w748634 ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), w289413 ϑ ν δ₁ G₁ P (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (w080660 (w547636 (h x.1).val F) (e.φ x.2.1)) = 1 ∧ ∀ α, (w547636 (h x.1).val F).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((w547636 (h x.1).val F).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) w659517
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, w112488 (Fin w) u u' θ ϑ ν (w553143 d F₁) G₁ P _ a B' w592866 hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) w659517 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, w064955])
      exact ⟨w, a, 1, w112488 (Fin w) u u' θ ϑ ν (w553143 d F₁) G₁ P _ a B' w592866 hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := w341874 w340002 E p m A τ₁ δ δ₁ y bs ring hδ s N n d N' d' r q e' l S (Fin q') u u' θ ϑ ν e F₁ G₁ P
        (h' j) t (M (some (.inr (j, t, α)))) w592866 hF' (hT' j A (A.val : A →+* E) _ Subtype.val_injective
          (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((w973823.w488702 o.w553143 _ _).trans (congrArg _ (em j))))
      have hc : ∀ β, (((w547636 (h' j).val F₁).coeff β : A) : E) = (w547636 (h j).val F).coeff β := fun β =>
        em j ▸ (coeff_map (A.val : A →+* E) _ _).symm
      have w573381 : ((w080660 (w547636 (h' j).val F₁) (e.φ t) : A) : E) = w080660 (w547636 (h j).val F) (e.φ t) :=
        em j ▸ (((w582664 s N A _).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc β)).mpr (hO.2 β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc β))) :)
      · rw [Subalgebra.coe_pow, w573381, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, w837908, hs⟩ := w420966 w340002 E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ (v167553 s N d)
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (w553143 d F₁) G₁ P M a b B hp w592866 w236842 fb ⟨none, M0, hQ none⟩
  have w430807 : ∀ i, ((v122109 τ₁ i : A) : E) = v122109 (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, w837908, fun O hO => ⟨?_, fun j w113447 => ?_⟩⟩
  · obtain ⟨μ, u1, w780697, w991243⟩ := w511153 O hO
    obtain ⟨R, hR, iR⟩ := v308409 O (of fun b i => D μ b (z μ i) / z μ i) w780697 w991243
    obtain ⟨w456038, w475049⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R * of fun a b => D μ a (τ₁ b), ?_, fun i => v274435 O π _ R _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ w456038 w475049 i I
      simp only [w064955, w430807] at this
      exact this
  · obtain ⟨u1, t, w780697⟩ := (e.good E O _ (gj j).w248965).1 w113447
    obtain ⟨α, v1, v2⟩ := w641148 O (fun a (β : w141595 s N d) => δ a ((w547636 (h j).val F).coeff β.1)) fun v w573381 =>
      v777704 w582664 bs inj (h j) v (all (gj j).w248965 (fun x => ∑ a, v a * δ a x = 0) (by simp) w573381)
    rw [hL] at v1 v2
    obtain ⟨w456038, w475049⟩ := hQ (some (.inr (j, t, α))) O ⟨w780697, fun β => ⟨u1 β,
      all (gj j).w248965 (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 β⟩⟩
    refine ⟨fun b => (α b).1, L j α, v1, fun i I => ?_⟩
    have := hs O hO _ w456038 w475049 i I
    simp only [M2, w430807] at this
    exact this

end w675311
