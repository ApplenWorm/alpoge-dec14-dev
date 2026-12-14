import P.M41489
import P.M56709
import P.M40629
set_option autoImplicit false

namespace w858682.P
end w858682.P
namespace w438756.P
open w858682 w858682.P
variable [v139598]
open MvPolynomial w955610 E291425 w740347 w456828 w439130.V.w618655 Sum
open Fintype (card)
noncomputable section
namespace w114293
variable {σ K Λ A B : Type} {g : ℕ}
theorem v751435 [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (t : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval t H) = aeval (fun i => φ (t i)) H := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg (eval₂Hom · _ H) (Subsingleton.elim _ _)
theorem w951490 [Field A] [Fintype σ] [Fintype K] (O : ValuationSubring A) (y : σ → A) (e : K ≃ σ) : w874281 O (fun k => y (e k)) = w874281 O y :=
  le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ _))
    (Finset.sup_le fun i _ => (congrArg (O.valuation <| y ·) (e.apply_symm_apply i)).ge.trans
      (Finset.le_sup (f := fun k => O.valuation (y (e k))) (Finset.mem_univ _)))
variable [Fintype σ] [DecidableEq σ]
def w097175 (μ : σ → Fin (g + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
def v424036 (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : MvPolynomial (K ⊕ Λ) ℤ := ∑ μ, X (inr (i μ)) * ∏ s, X (inl (e s)) ^ (μ s : ℕ)
theorem w635550 [CommRing A] [Algebra ℤ A] (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) (w : K → A) (m : Λ → A) :
    aeval (Sum.elim w m) (v424036 e i) = ∑ μ, m (i μ) * ∏ s, w (e s) ^ (μ s : ℕ) := by simp [v424036]
theorem ex [Field A] [CharZero A] {π : MvPolynomial σ ℚ} (h : π.totalDegree ≤ g) (w : σ → A) :
    ∑ μ : σ → Fin (g + 1), (π.coeff (w097175 μ) : A) * ∏ s, w s ^ (μ s : ℕ) = aeval w π := by
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image (w097175 (g := g))) (fun d m => Finset.mem_image.2 ⟨fun i => ⟨d i,
    Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree π i).trans h))⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩) fun d _ n => by rw [notMem_support_iff.1 n, map_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)]
  rfl
theorem v811181 (h : card σ ≤ g) : Le 3 (T 0 g) (card (σ → Fin (g + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact ((Le.v570375 (w433651 0 g)).add .v952775).pow (.v570375 (w718892 0 h))
theorem w067072 (h : card σ ≤ g) (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : v992012 (T 4 g) (v424036 e i) :=
  have x : ∀ o, v992012 1 (X o : MvPolynomial (K ⊕ Λ) ℤ) := (w283160 _ σ 0 0 0 0).2.2.1
  (w283160 _ σ _ _ _ 0).1 (w560616 4 0 ((Le.add .v952775 ((Le.v570375 (w718892 0 h)).mul (.v570375 (w433651 0 g)))).add (v811181 h)))
    ((w283160 _ _ (1 + card σ * g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => (w283160 _ σ _ _ _ _).2.2.2.2.2.2.1 (x _)
      ((w283160 _ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun s _ => (w283160 _ σ _ g _ 0).1 ((mul_one _).trans_le (μ s).is_le)
        ((w283160 _ σ 1 0 _ 0).2.2.2.2.2.2.2.1 (x _) _)).2).1
end w114293
open w114293
attribute [local irreducible] T W in
theorem w710418 (ht : w527224) : w851953 := fun L κ B₀ A₁ A₂ ι 𝒜 τ ρ _ _ _ _ _ _ _ _ _ _ _ n g e D w S π₁ π₂ F p q s b dg cr w002935 c e0 d₁ d₂ w528889 bs hF hq w510753 => by
  classical
  have c₂ : card (B₀ ⊕ κ) ≤ g := le_of_add_le_right w002935.2.1
  have c₁ : card B₀ ≤ g := le_of_add_le_left (Fintype.card_sum.ge.trans c₂)
  have w221899 : ∀ {σ : Type} {a} {P : MvPolynomial σ ℤ}, v992012 a P → a ≤ T 9 g → v992012 (T 9 g) P := fun h l => (w283160 _ κ _ _ _ 0).1 l h
  let Λ := A₁ × (B₀ → Fin (g + 1)) ⊕ A₂ × (B₀ ⊕ κ → Fin (g + 1))
  let θ : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → MvPolynomial ((B₀ ⊕ κ) ⊕ Λ) ℤ :=
    Sum.elim (fun l => X (inl l)) (Sum.elim (fun a => v424036 inl fun μ => inl (a, μ)) fun a => v424036 id fun μ => inr (a, μ))
  have w019165 : ∀ o, v992012 (T 4 g) (θ o) := by
    rintro (l | a | a)
    exacts [(w283160 _ κ _ _ _ 0).1 (le_trans (by decide) (w896229 4 g)) ((w283160 _ κ 0 0 0 0).2.2.1 _), w067072 c₁ _ _, w067072 c₂ _ _]
  let lam : Λ → ℚ := Sum.elim (fun a => (π₁ a.1).coeff (w097175 a.2)) fun a => (π₂ a.1).coeff (w097175 a.2)
  have e1 : ∀ o, aeval (Sum.elim w fun l => (lam l : L)) (θ o) =
      Sum.elim w (Sum.elim (fun a => aeval (w ∘ inl) (π₁ a)) fun a => aeval w (π₂ a)) o := by
    rintro (l | a | a)
    exacts [aeval_X _ _, (w635550 _ _ _ _).trans (ex (d₁ a) (w ∘ inl)), (w635550 _ _ _ _).trans (ex (d₂ a) w)]
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .v570375 (w718892 0 h)
  obtain ⟨mu, h1, h2⟩ := ht L _ Λ ι 𝒜 n (T 9 g) e D w S lam (fun a => aeval θ (F a)) (fun a => card (ρ a)) (fun _ => card τ)
    (fun a i => θ (inr (inr (p a ((Fintype.equivFin _).symm i))))) (θ (inr (inr q))) (fun a k => s a ((Fintype.equivFin τ).symm k)) cr
    ⟨w002935.1, w718892 9 w002935.2.1, fun l => (w002935.2.2 l).imp fun _ h => ⟨h.1, w221899 h.2.1 (w433651 9 g), h.2.2⟩⟩ (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, add_assoc _ e]
      exact w560616 6 0 ((((G 3 (by omega)).mul (v811181 c₁)).add ((G 3 (by omega)).mul (v811181 c₂))).add (G 5 (by omega)))) e0
    (fun a => w221899 ((w283160 _ _ g _ _ 0).2.2.2.2.2.2.2.2.2.2.2.1 (w528889 a) θ w019165)
      (w560616 2 4 ((Le.v570375 (w433651 4 g)).add ((Le.v570375 (w433651 4 g)).mul (.v570375 le_rfl)))))
    (w221899 (w019165 _) (w459084 (by omega) le_rfl)) (fun a => ⟨fun _ => w221899 (w019165 _) (w459084 (by omega) le_rfl), fun _ => w221899 (bs _ _) (w433651 9 g)⟩)
    (fun a => by rw [comp_aeval_apply, _root_.funext e1]; exact hF a) ((e1 _).trans_ne hq) fun a i => by
      rw [e1, e1, _root_.funext fun O => w951490 O (fun k => aeval w (s a k)) (Fintype.equivFin τ).symm]
      exact w510753 a _
  refine ⟨fun a => ∑ μ, mu (inl (a, μ)) * ∏ t, (b t : w687479) ^ (μ t : ℕ),
    fun x a => aeval (Sum.elim (fun l => ((Sum.elim b x l : v641076) : w687479)) mu) (θ (inr (inr a))), fun x u hu sp => ?_⟩
  have e2 : ∀ a, aeval (Sum.elim (fun l => ((Sum.elim b x l : v641076) : w687479)) mu) (aeval θ (F a)) = aeval u (F a) := fun a => by
    rw [comp_aeval_apply, hu]
    refine congrArg (aeval · _) (_root_.funext ?_)
    rintro (l | a | a)
    exacts [aeval_X _ _, w635550 _ _ _ _, rfl]
  subst hu
  refine ⟨fun a => (e2 _).symm.trans (h1 _ sp a), fun H H1 ne hH => ?_⟩
  obtain ⟨h3, h4⟩ := h2 v139598.K (Sum.elim b x) H _ dg H1
    (fun f z => (map_eq_zero (algebraMap v641076 w687479)).1 ((v751435 _ _ f).trans (sp f z))) ne fun l =>
    (w456828.C.w816299.w466653 (algebraMap v641076 w687479) _).ge.trans (le_of_eq_of_le (b := v818239 ![1, ((Sum.elim b x l : v641076) : w687479)])
      (congrArg v818239 (_root_.funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap v641076 w687479), rfl⟩))) (hH l))
  refine ⟨(e2 _).symm.trans_ne h3, fun a w573381 => ?_⟩
  have := h4 a (Finset.univ.map .inl) fun O o => (w573381 O fun l => o _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).imp fun ξ =>
    (w951490 O (fun k => aeval (Sum.elim b x) (s a k)) (Fintype.equivFin τ).symm).trans
  rw [Finset.card_map] at this
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg v818239 (_root_.funext fun i => ?_))
    (w740347.v514832.w569644 _ (Fintype.equivFin (ρ a)))) e.cast_nonneg) (this.trans (add_le_add ((w456828.C.w816299.w466653 (algebraMap v641076 w687479) _).ge.trans
      (le_of_eq_of_le (congrArg v818239 (_root_.funext fun i => v751435 _ _ _)) (w740347.v514832.w569644 (fun k => aeval (fun l => ((Sum.elim b x l : v641076) : w687479)) (s a k))
        (Fintype.equivFin τ).symm))) le_rfl))
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end w438756.P
