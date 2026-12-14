import P.M93984
import P.M77096

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace w675311.B
open w616679

theorem w790561.w514042 {N : ℕ} {A E J : Type} [CommRing A] [CommRing E] (f : A →+* E) (G : J → v288669 N A) (q : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : w236494 (w910061 f G) q = f (w236494 G q) :=
  RingHom.congr_fun (show w236494 (w910061 f G) = f.comp (w236494 G) from MvPolynomial.ringHom_ext (fun c => by simp) fun u => by simp [w236494, w910061, coeff_map]) q

theorem w362066 : w639336 → w352521 → w094564 → w900295 → w727812 → w728145 → w766228 → w183804 → w451000 → w539223 → w869626 := by
  intro o w573381 w902116 pa w603763 w153357 pm pu el w281353 N n d p E R J H _ _ _ _ _ _ τ δ G x₀ base dim w281695 gt va w097175 _
  obtain ⟨u, u', w573381⟩ := w573381 N n d
  obtain ⟨el⟩ := el N (N - (n + 1)) d J
  obtain ⟨u₁, w281353⟩ := w281353 N n d u u' J el
  choose T₀ f₀ sp using fun h => o.w780749 N n d 0 0 E _ _ (w097175 h).1
  obtain ⟨t, ht⟩ := ((el.good E ⊤ _ (w097175 none).1.1).1 (by
    have s : Function.Surjective (⊤ : ValuationSubring E).subtype := fun a => ⟨⟨a, ValuationSubring.mem_top a⟩, rfl⟩
    choose G₀ e using fun j => map_surjective _ s (G none j)
    refine ⟨G₀, funext e, fun K _ φ x h => ?_⟩
    obtain ⟨ι, κ, g, -, w⟩ := (sp none _ _ G₀ Subtype.val_injective (fun a _ => s a) (funext e)).2.1 K φ x h
    exact ⟨ι, κ, right_ne_zero_of_mul (eval₂_mul φ x ▸ w)⟩)).2
  have w155750 : w236494 (G none) (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := o.rings w340002 E p τ δ (insert (w236494 (G none) (el.φ t))⁻¹ ((⋃ h, T₀ h) ∪ ((⋃ h, ⋃ j, range (G h j).coeff) ∪ ⋃ i, ⋃ j, δ i '' range (G none j).coeff))) base
    (((finite_iUnion f₀).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union (finite_iUnion fun i => finite_iUnion fun _ => (fin _).image _))).insert _)
  simp only [insert_subset_iff, union_subset_iff, iUnion_subset_iff] at hy
  obtain ⟨w223984, y2, w501625, w822701⟩ := hy
  have w989778 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have w002935 : ∀ A : Subalgebra w340002 E, A₀ ≤ A → ∀ h, ∃ F₁ : J → v288669 N A, w910061 (A.val : A →+* E) F₁ = G h ∧ w128340 n d 0 0 F₁ := fun A l h => by
    choose F₁ e using fun j => lift A (G h j) fun x m => l (w989778 (w501625 h j m))
    exact ⟨F₁, funext e, sp h A _ _ Subtype.val_injective (fun x m => ⟨⟨x, l (w989778 (y2 h m))⟩, rfl⟩) (funext e)⟩
  choose δ₀ hδ₀ using fun i => v163401 A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, w989778 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, w989778 ⟨i, rfl⟩⟩
  obtain ⟨κ, w236842⟩ := o.bounded w340002 E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, η, D, ω, x, w590779, w628036, int⟩ := w902116 N n d p E R J H τ δ G x₀ base dim w281695 gt va w097175 m κ y A₀ r₀ fun j α => w989778 (w501625 none j ⟨α, rfl⟩)
  obtain ⟨N', d', q, e, q', l, S, G', P, z, w156992⟩ := pa w340002 E L J n r m p κ τ δ y A₀ η D ω base r₀ w590779 N d (Option H) G x w628036
  choose T₁ f₁ w603763 using fun h h' => w603763 w340002 E L J n r m p κ τ δ y A₀ η D ω base r₀ w590779 N d N' d' q e q' l S (G h) (x h) (x h') G' (P h) (P h') z (w628036 h) (w156992 h) (w156992 h')
  choose T₂ f₂ w153357 using fun h => w153357 w340002 E L J n r m p κ τ δ y A₀ η D ω base r₀ w590779 N d N' d' q e q' l S (G h) (x h) (x h) G' (P h) (P h) z (w628036 h) (w156992 h) (w156992 h)
  obtain ⟨T₃, f₃, pu⟩ := pu w340002 E L J n r m p κ τ δ y A₀ η D ω base r₀ w590779 N d N' d' q e q' l S _ _ _ G' _ _ z (w628036 none) (w156992 none) (w156992 none)
  obtain ⟨w517110, f₄, pm⟩ := pm w340002 E L J n r m p κ τ δ y A₀ η D ω base r₀ w590779 N d N' d' q e q' l S _ _ _ G' _ _ z (w628036 none) (w156992 none) (w156992 none)
  obtain ⟨c, θ, ϑ, ν, w361798, iter, w118672⟩ := w573381 ⟨N, n, d, N', d', r, q, e, l, S⟩ J (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', w361798, (w156992 none).w002935, w118672, fun T w298886 => ?_⟩
  obtain ⟨Δ, A, w024994, r₁, hT⟩ := (o.rings w340002 E p τ δ ((T ∪ (((⋃ h, ⋃ h', T₁ h h') ∪ ⋃ h, T₂ h) ∪ (T₃ ∪ w517110))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ h, ⋃ β, range ((P h).h β).coeff) ∪
    ((⋃ h, ⋃ β, range ((P h).u β).coeff) ∪ ⋃ h, ⋃ β, ⋃ i, ⋃ j, range ((P h).ψ β i j).coeff))) base ((w298886.union (((finite_iUnion fun h => finite_iUnion (f₁ h)).union (finite_iUnion f₂)).union
      (f₃.union f₄))).union (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, w823203, w748634⟩, ⟨c1, c2⟩, w915672, w905775⟩ := hT
  have eA : A = Algebra.adjoin w340002 (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  choose F₁ g₁ w865175 using w002935 A h
  choose δ₁ hδ₁ using fun i => v163401 A (δ i) (r₁.keep i)
  choose G₁ w659517 using fun j => lift A _ (c1 j)
  choose w284578 w766643 using fun g β => lift A _ (c2 g β)
  choose w205455 w012213 using fun g β => lift A _ (w915672 g β)
  choose w301662 w208323 using fun g β i j => lift A _ (w905775 g β i j)
  let P₁ : Option H → w689945 ⟨N, n, d, N', d', r, q, e, l, S⟩ A := fun g => ⟨w284578 g, w205455 g, w301662 g⟩
  have w188036 : ∀ g, (P₁ g).w910061 (A.val : A →+* E) = P g := fun g => by simp only [w689945.w910061, P₁, w766643, w012213, w208323]
  have w781605 : w910061 (A.val : A →+* E) G₁ = G' := funext w659517
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have w603763 := fun g g' => w603763 g g' A τ₁ y₁ _ G₁ _ _ fg (t1 g g') (fun _ => rfl) (fun _ => rfl) (g₁ g) w781605 (w188036 g) (w188036 g')
  have w592866 : ∀ g, w374004 w340002 u u' θ ϑ ν (F₁ g) G₁ (P₁ g) := fun g =>
    ⟨iter, w865175 g, (w603763 g g).1, (w603763 g g).2.1, w153357 g A τ₁ y₁ _ G₁ _ _ fg (t2 g) (fun _ => rfl) (fun _ => rfl) (g₁ g) w781605 (w188036 g) (w188036 g)⟩
  obtain ⟨B₁, w281353⟩ := w281353 w340002 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν _ G₁ _ (w592866 none)
  obtain ⟨B, hB⟩ := w236842 Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ _ (B₁ * p) w024994 eA (fun U Φ sh => (o.w378954 w340002 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) (w592866 none)
    (pu A τ₁ y₁ _ G₁ _ _ fg w823203 (fun _ => rfl) (fun _ => rfl) (g₁ none) w781605 (w188036 none) (w188036 none) ⟨w002935 A₀ le_rfl none, int⟩)
    (pm A τ₁ y₁ _ G₁ _ _ fg w748634 (fun _ => rfl) (fun _ => rfl) (g₁ none) w781605 (w188036 none) (w188036 none)) fun φ R v w588463 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ j α, ((F₁ none j).coeff α : E) = (G none j).coeff α := fun j α => g₁ none ▸ (coeff_map (A.val : A →+* E) (F₁ none j) α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [w737743, MultilinearMap.map_coord_zero _ 0 (by simp [v680926])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : w236494 (F₁ none) (el.φ t) * ⟨(w236494 (G none) (el.φ t))⁻¹, h (w989778 w223984)⟩ = 1 := Subtype.ext (by
        have := w790561.w514042 (A.val : A →+* E) (F₁ none) (el.φ t)
        rw [g₁] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ w155750))
      refine v952775 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ w223984)
        (w281353 φ t 1 ![v] R (p * ‖v‖ * R) w588463 (by have := norm_pos_iff.2 v0; positivity) fun g α => ⟨le _ (w501625 none g ⟨α, (cf g α).symm⟩), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (w822701 j g ⟨_, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, w781605, fun g => ⟨g₁ g, w592866 g, (w603763 none g).2.2⟩, hB⟩

end w675311.B
