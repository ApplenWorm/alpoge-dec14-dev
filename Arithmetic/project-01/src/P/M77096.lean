import P.M18148

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace w675311.w616679
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem fin {σ : Type} (f : MvPolynomial σ E) : (range f.coeff).Finite :=
  ((f.support.finite_toSet.image f.coeff).insert 0).subset (range_subset_iff.2 fun m =>
    (eq_or_ne (f.coeff m) 0).imp id fun h => ⟨m, mem_support_iff.2 h, rfl⟩)

theorem lift {σ : Type} (A : Subalgebra k E) (f : MvPolynomial σ E) (h : range f.coeff ⊆ A) : ∃ g : MvPolynomial σ A, map (A.val : A →+* E) g = f :=
  ⟨∑ m ∈ f.support, monomial m ⟨f.coeff m, h ⟨m, rfl⟩⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => map_monomial _ _ _).trans f.as_sum.symm⟩

theorem v163401 (A : Subalgebra k E) (δ : Derivation k E E) (h : ∀ x ∈ A, δ x ∈ A) : ∃ δ' : Derivation k A A, ∀ x : A, (δ' x : E) = δ x :=
  ⟨Derivation.mk' { toFun := fun x => ⟨δ x, h x x.2⟩, map_add' := fun a b => Subtype.ext (map_add δ (a : E) b), map_smul' := fun c a => Subtype.ext (δ.map_smul c (a : E)) }
    fun a b => Subtype.ext (δ.leibniz (a : E) b), fun _ => rfl⟩

theorem w204705 {N n d a b : ℕ} {A J : Type} [CommRing A] {G : J → v288669 N A} (h : w128340 n d a b G) : w128340 n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, -, li, sp, -⟩ := h3 K φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun _ _ => by simp⟩

theorem w910682 (tb : w416430) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : w572068 s N A) : w910061 φ (w553143 d F) = w553143 d (map φ F) := by
  obtain ⟨⟨ε, -, hε⟩, -⟩ := tb s N d
  funext β
  ext α
  rw [w910061, hε, coeff_map, coeff_map, hε]

theorem v952775 {x z ψ w B R v : ℝ} {u u₁ p : ℕ} (hx : 0 ≤ x) (hψ : 0 ≤ ψ) (hw : 0 ≤ w) (h1 : ψ * w = 1) (h2 : w ≤ R)
    (h : x * ψ ^ (u * 1) ≤ (B * R ^ u₁ * (p * v * R)) ^ 1 * z) : x ≤ B * p * R ^ (u₁ + u + 1) * v * z := by
  rw [mul_one, pow_one] at h
  calc x = x * ψ ^ u * w ^ u := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    _ ≤ B * R ^ u₁ * (p * v * R) * z * R ^ u :=
      mul_le_mul h (pow_le_pow_left₀ hw h2 u) (pow_nonneg hw u) ((mul_nonneg hx (pow_nonneg hψ u)).trans h)
    _ = _ := by ring
end w675311.w616679

namespace w675311
open w616679
attribute [local irreducible] w141595 w547636 w770926 w553143

theorem w252152 : v119115 → w983438 → w950587 → w062003 → w674121 → w838378 → w646016 → w426383 → w855431 → w742713 → w191989 → v992012 → w637022 := by
  intro o w573381 w902116 w510753 pa w603763 w153357 pu pm sl w281353 w236842 s N n d a b p E _ _ τ δ F ha hb base w281695 inj _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap w340002 E).injective
  obtain ⟨u, u', w573381⟩ := w573381 N n d
  obtain ⟨el⟩ := o.w561891 s N (N - (n + 1)) d
  obtain ⟨u₁, w281353⟩ := w281353 s N n d u u' el
  obtain ⟨t, ht⟩ := ((el.good E ⊤ F w281695.w248965).1 ((o.w149801 s N n d a b E F).1 w281695).2.2).2
  have w155750 : w080660 F (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨T₀, f₀, sp⟩ := o.w780749 N n d a b E _ _ w281695.nice.1
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := w510753 w340002 E p τ δ (insert (w080660 F (el.φ t))⁻¹ (T₀ ∪ (range F.coeff ∪ ⋃ i, δ i '' range F.coeff))) base
    ((f₀.union ((fin F).union (finite_iUnion fun i => (fin F).image _))).insert _)
  have w989778 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have w002935 : ∀ A : Subalgebra w340002 E, A₀ ≤ A → ∃ F₁ : w572068 s N A, map (A.val : A →+* E) F₁ = F ∧ w910061 (A.val : A →+* E) (w553143 d F₁) = w553143 d F ∧ w128340 n d a b (w553143 d F₁) := fun A h => by
    obtain ⟨F₁, e⟩ := lift A F fun x m => h (w989778 (hy (.inr (.inr (.inl m)))))
    have e' := (w910682 o.w553143 (d := d) _ F₁).trans (congrArg _ e)
    exact ⟨F₁, e, e', sp A _ _ Subtype.val_injective (fun x m => ⟨⟨x, h (w989778 (hy (.inr (.inl m))))⟩, rfl⟩) e'⟩
  obtain ⟨F₀, -, g₀, -, -, e₀, γ₀, can⟩ := w002935 A₀ le_rfl
  choose δ₀ hδ₀ using fun i => v163401 A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, w989778 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, w989778 ⟨i, rfl⟩⟩
  obtain ⟨κ, w236842⟩ := w236842 w340002 E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, l₀, S₀, x, D, ω, w464261⟩ := w902116 s N n d a b p E τ δ F ha hb base w281695 inj m e₀ κ y A₀ _ γ₀ r₀ g₀ can
  obtain ⟨N', d', q, e, q', l, S, G', P, z, w156992⟩ := pa w340002 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) w281695.nice.1.1 can w464261
  obtain ⟨T₁, f₁, w603763⟩ := w603763 w340002 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) w281695.nice.1.1 can w464261 N' d' q e q' l S G' P z w156992
  obtain ⟨T₂, f₂, w153357⟩ := w153357 w340002 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) w281695.nice.1.1 can w464261 N' d' q e q' l S G' P z w156992
  obtain ⟨T₃, f₃, pu⟩ := pu w340002 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) w281695.nice.1.1 can w464261 N' d' q e q' l S G' P z w156992
  obtain ⟨w517110, f₄, pm⟩ := pm w340002 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) w281695.nice.1.1 can w464261 N' d' q e q' l S G' P z w156992
  obtain ⟨c, θ, ϑ, ν, w361798, iter⟩ := w573381 ⟨N, n, d, N', d', r, q, e, l, S⟩ (v167553 s N d) (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', w361798, w156992.w002935, fun T w298886 => ?_⟩
  obtain ⟨Δ, A, w024994, r₁, hT⟩ := (w510753 w340002 E p τ δ ((T ∪ (T₁ ∪ T₂ ∪ (T₃ ∪ w517110))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ β, range (P.h β).coeff) ∪
    ((⋃ β, range (P.u β).coeff) ∪ ⋃ β, ⋃ i, ⋃ j, range (P.ψ β i j).coeff))) base ((w298886.union ((f₁.union f₂).union (f₃.union f₄))).union
      (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, w823203, w748634⟩, ⟨c1, c2⟩, w915672, w905775⟩ := hT
  have eA : A = Algebra.adjoin w340002 (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  obtain ⟨F₁, w772004, g₁, w865175⟩ := w002935 A h
  choose δ₁ hδ₁ using fun i => v163401 A (δ i) (r₁.keep i)
  choose G₁ w659517 using fun j => lift A _ (c1 j)
  choose w284578 w766643 using fun β => lift A _ (c2 β)
  choose w205455 w012213 using fun β => lift A _ (w915672 β)
  choose w301662 w208323 using fun β i j => lift A _ (w905775 β i j)
  let P₁ : w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ A := ⟨w284578, w205455, w301662⟩
  have w188036 : P₁.w910061 (A.val : A →+* E) = P := by simp only [w689945.w910061, P₁, w766643, w012213, w208323]
  have w781605 : w910061 (A.val : A →+* E) G₁ = G' := funext w659517
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have w603763 := w603763 A τ₁ y₁ _ G₁ P₁ fg t1 (fun _ => rfl) (fun _ => rfl) g₁ w781605 w188036
  have w592866 : w374004 w340002 u u' θ ϑ ν (w553143 d F₁) G₁ P₁ := ⟨iter, w204705 w865175, w603763.1, w603763.2, w153357 A τ₁ y₁ _ G₁ P₁ fg t2 (fun _ => rfl) (fun _ => rfl) g₁ w781605 w188036⟩
  have m1 : w547636 (1 : GL (Fin N) A).val F₁ = F₁ := (o.w547636 s N A F₁).1
  obtain ⟨B₁, w281353⟩ := w281353 w340002 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν F₁ G₁ P₁ 1 w592866
    ((support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective).ge.trans (w772004.symm ▸ w281695.w248965)) (m1.symm ▸ w204705 w865175)
  rw [m1] at w281353
  obtain ⟨B, hB⟩ := w236842 Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ P₁ (B₁ * p) w024994 eA (fun U Φ sh => (sl w340002 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) w592866
    (pu A τ₁ y₁ _ G₁ P₁ fg w823203 (fun _ => rfl) (fun _ => rfl) g₁ w781605 w188036) (pm A τ₁ y₁ _ G₁ P₁ fg w748634 (fun _ => rfl) (fun _ => rfl) g₁ w781605 w188036) fun φ R v w588463 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ α, (F₁.coeff α : E) = F.coeff α := fun α => w772004 ▸ (coeff_map (A.val : A →+* E) F₁ α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [w737743, MultilinearMap.map_coord_zero _ 0 (by simp [v680926])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : w080660 F₁ (el.φ t) * ⟨(w080660 F (el.φ t))⁻¹, h (w989778 (hy (.inl rfl)))⟩ = 1 := Subtype.ext (by
        have := ((o.w547636 s N A F₁).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (el.φ t)
        rw [w772004] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ w155750))
      refine v952775 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ (hy (.inl rfl)))
        (w281353 φ t 1 ![v] R (p * ‖v‖ * R) w588463 (by have := norm_pos_iff.2 v0; positivity) fun α => ⟨le _ (hy (.inr (.inr (.inl ⟨α, (cf α).symm⟩)))), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hy (.inr (.inr (.inr (mem_iUnion.2 ⟨j, _, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)))))) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, w772004, w781605, w592866, hB⟩

end w675311
