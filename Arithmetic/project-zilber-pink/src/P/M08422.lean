import P.M80317
import P.M12003

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w474055
open Set w810138.F v805736.w446365 w810138.w884170
open MvPolynomial (C eval isHomogeneous_X isHomogeneous_C_mul_X)

variable {A κ B : Type} {Y V : Set A} {θ : A → κ → ℂ} {c δ w : ℕ}
theorem w312980 (h : w133511 θ c V) (f : A → B) (k : ∀ p ∈ V, ∀ q ∈ V, w810138.w478944 (θ p) (θ q) → f p = f q) : (f '' V).encard ≤ c := by
  obtain ⟨s, l, b⟩ := exists_subset_bijOn V f
  rw [← b.image_eq, b.injOn.encard_image]
  by_contra n
  obtain ⟨t, u, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset A using finite_of_encard_eq_coe (k := c + 1) e
  have := h t (u.trans l) fun p a q d r => b.injOn (u a) (u d) (k p (l (u a)) q (l (u d)) r)
  rw [encard_coe_eq_coe_finsetCard] at e
  norm_cast at e; omega
theorem v892529 (ne : ∀ x ∈ Y, θ x ≠ 0) (h : v468098 Y θ δ V) (c₀ : κ) (j : Fin w → κ) (t : Fin w → ℂ) :
    v468098 Y θ (δ + 1) {x ∈ V | ∀ i, θ x (j i) = t i * θ x c₀} := by
  obtain ⟨T, h, rfl⟩ := h
  refine ⟨{Q | ∃ o, (∃ P ∈ T, Q = P * .X o) ∨ ∃ i, Q = .X o ^ δ * (.X (j i) - C (t i) * .X c₀)}, ?_, Subset.antisymm ?_ fun x ⟨m, u⟩ => ?_⟩
  · rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [(h P m).mul (isHomogeneous_X ℂ o), (MvPolynomial.isHomogeneous_X_pow o δ).mul ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _))]
  · rintro x ⟨⟨m, u⟩, v⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [by simp [u P m], by simp [v i]]
  obtain ⟨o, (z : θ x o ≠ 0)⟩ := Function.ne_iff.1 (ne x m)
  exact ⟨⟨m, fun P k => by simpa [z] using u _ ⟨o, .inl ⟨P, k, rfl⟩⟩⟩, fun i => by simpa [z, sub_eq_zero] using u _ ⟨o, .inr ⟨i, rfl⟩⟩⟩

theorem w367446 : w461763 := fun aut w193516 n1 w595371 w303567 p2 w042049 w734003 A κ _ X θ 𝒯 w060384 sp w632472 ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨Fintype.card (Σ w : Fin (w810138.F.dim X (w357546 θ) X + 1), κ × (Fin w → κ)) * c, fun V v => ?_⟩
  obtain ⟨-, -, -, w097175, N⟩ := n1 A X (w357546 θ) (w595371 A κ X θ 𝒯 M).1
  have w321856 : w810138.F.v556251 X (w357546 θ) V := let ⟨T, a, e⟩ := v; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((w303567 A κ X θ).1 V w321856).1
  obtain ⟨K, w484959, w488808, w243246, w076561⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := w628283 (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, w963267 _, w642057 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ w704162 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => w076561 (b m), d⟩
  obtain ⟨-, a3, w462446⟩ := w042049 A κ X θ 𝒯 w060384 sp w632472 ζ M S
  have w583709 := (p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K w488808
  have w222759 : ∀ p ∈ X, p ∈ w810138.F.v807956 X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  choose t ht using (aut K w484959).2
  refine w361913 (S := fun i => w810138.F.v807956 X θ K '' {p ∈ {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} |
    ¬ w810138.F.v383889 X θ sp {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} p}) (fun i => w312980 (h _ (v892529 M.ne v _ _ _)) _ fun p a q b r =>
      (((w462446 (.refl ℂ) rfl).2 p q ⟨w253824 w321856 a.1.1, w253824 w321856 b.1.1, r⟩).2 K fun _ _ => rfl).1.symm) fun W w => ?_
  obtain ⟨p, m, l⟩ := (p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 w484959)
  have w322294 := w253824 w.1.1 m
  have lw : w810138.F.v807956 X θ K p = W := by_contra fun n => by
    have lt : W ⊂ w810138.F.v807956 X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (w583709 p w322294).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (w583709 p w322294).1 lt
    rw [(a3 K w488808 p w322294).2 W m l, (a3 K w488808 p w322294).2 _ (w222759 p w322294) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p w322294)
  obtain ⟨j, hj⟩ := (((w583709 p w322294).2 c₀ c0).2 (w810138.F.dim X (w357546 θ) W)).1 (by rw [lw])
  obtain ⟨σ, w273112, w808800⟩ := (w193516 K w484959).1 _ _ _ hj (ht _)
  obtain ⟨q, w391106, -⟩ := S.w670872 σ (w273112 ζ w243246) p w322294
  obtain ⟨a, a0, pr⟩ := w391106.2.2
  have hθ : ∀ c, θ q c = a * σ (θ p c) := fun c => by simpa using congrFun pr c
  have c1 : θ q c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero a0 ((map_ne_zero σ).2 c0)
  have w109547 : ∀ i, w810138.F.v343061 θ c₀ q (j i) = t _ i := fun i => Eq.trans (by
    simp only [Function.comp, w810138.F.v343061, hθ, map_div₀]; exact mul_div_mul_left _ _ a0) (w808800 i)
  obtain rfl : w810138.F.v807956 X θ K q = W := (((w462446 σ (w273112 ζ w243246)).2 p q w391106).2 K w273112).1.trans lw
  have w887069 := w734003 A κ X θ 𝒯 w060384 sp w632472 ζ M S K w484959 w488808 V ⟨T, hT, e⟩ q w391106.2.1 w c₀ j c1 ((funext w109547 : w810138.F.v343061 θ c₀ q ∘ j = _) ▸ ht _)
  simp only [w109547] at w887069
  exact ⟨⟨⟨_, Nat.lt_succ_of_le (w097175 _ X (w253824 w.1.1))⟩, c₀, j⟩, q, ⟨⟨w.2.1 (w222759 q w391106.2.1), fun i =>
    w109547 i ▸ (div_mul_cancel₀ _ c1).symm⟩, w887069⟩, rfl⟩

end w581521.v405338.w474055
