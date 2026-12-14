import P.M17918
import P.M99442
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module w341306 w341306.w618655 w675311.E w675311.B w675311.E.w836303
open w675311.E.w263788 (v458770 w818388 w620623)
open Fintype (card)
namespace w675311.C
theorem v998734.v182749 {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] [Fintype J] (ψ : A →+* B) (G : J → v288669 N A) :
    (∀ q : _ → v288669 N A, map ψ (∑ j, q j * v458770 c G j) = ∑ j, map ψ (q j) * v458770 c (w910061 ψ G) j) ∧ (∀ l (e : ℕ), map ψ (X l ^ e : v288669 N A) = X l ^ e) ∧ ∀ n e, w626225 (v458770 c (w910061 ψ G)) n e = (w626225 (v458770 c G) n e).map ψ := by
  have e : ∀ j, v458770 c (w910061 ψ G) j = map ψ (v458770 c G j) := fun j => (w818388 ψ G j).symm
  exact ⟨fun q => by simp only [map_sum, map_mul, e], fun l e => by rw [map_pow, map_X], fun n k => Matrix.ext fun α p => by
    simp only [Matrix.map_apply, w626225, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one, e]⟩
theorem v998734.hom (o : w725441) {N c d q : ℕ} {A : Type} [CommRing A] {G : Fin q → v288669 N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : (v458770 c G j).IsHomogeneous (w732350 c d j) := by
  obtain j | j := j
  · rw [v458770, w732350, Sum.elim_inl, Sum.elim_inl]
    exact h j
  · rw [v458770, w732350, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c h _ _
theorem v998734.v857391 (o : w725441) {N c : ℕ} {A J : Type} [CommRing A] [Fintype J] {G : J → v288669 N A} : v589840 c G ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ¬ w662836 (gen (v458770 c G)) φ x := by
  refine forall₄_congr fun k _ φ x => ?_
  rw [((o.gen N A _ _).1 k φ x).1, ((o.gen N A _ _).1 k φ x).1, Sum.forall, Prod.forall, ← and_assoc, not_and]
  simp only [v458770, Sum.elim_inl, Sum.elim_inr, not_forall, ne_eq]
theorem v998734.v122109 (o : w725441) (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → v288669 N K) :
    (∀ Z, w960028 Z c e G → w960028 (φ '' Z) c e (w910061 φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O → w960028 Z c e (w910061 φ G) → w206144 c O G := by
  have i : ∀ {Z} {f : v288669 N K}, w231743 Z e f → w231743 (φ '' Z) e (map φ f) := fun {_ f} a =>
    ⟨(Finset.sup_mono (support_map_subset φ f)).trans a.1, fun α => ⟨_, a.2 α, (coeff_map φ f α).symm⟩⟩
  refine ⟨fun Z h => ⟨fun j => i (h.1 j), fun l => (h.2 l).elim fun q a => ⟨fun j => map φ (q j), fun j => i (a.1 j), ?_⟩⟩, fun O Z w582664 h => ?_⟩
  · exact ((v182749 (c := c) φ G).2.1 l e).symm.trans ((congrArg (map φ) a.2).trans ((v182749 φ G).1 q))
  let ψ : O →+* L := φ.comp O.subtype
  replace w582664 : Z ⊆ Set.range ψ := fun x a => (w582664 a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  choose G₀ e0 using fun j => w620623 ψ fun α => w582664 ((h.1 j).2 α)
  refine ⟨G₀, funext fun j => map_injective φ φ.injective ((map_map O.subtype φ (G₀ j)).trans (e0 j)), (v857391 o).2 fun k _ χ x on => ?_⟩
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  rw [← show w910061 ψ G₀ = w910061 φ G from funext e0] at h
  obtain ⟨q, a, b⟩ := h.2 l
  choose q₀ eq using fun j => w620623 ψ fun α => w582664 ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  have u : X l ^ e = ∑ j, q₀ j * v458770 c G₀ j := map_injective ψ (φ.injective.comp O.subtype_injective)
    (((v182749 (c := c) ψ G₀).2.1 l e).trans (b.trans ((v182749 ψ G₀).1 q₀).symm))
  have := on.2 _ (u.symm ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)) : X l ^ e ∈ gen (v458770 c G₀))
  rw [eval₂_pow, eval₂_X] at this
  exact pow_ne_zero e xl this
open v998734 in
theorem w653238 : w725441 → w217398 := by
  refine fun o => ⟨v122109 o, ?_⟩
  obtain ⟨f, hf, w007793⟩ := o.w749904
  obtain ⟨g, hg, w833695⟩ := o.w277308
  obtain ⟨C₀, hC, k⟩ := v879687 o.w382273 hf hg
  refine ⟨C₀, hC, fun σ N c d q M K _ _ G sz M0 hG go => ?_⟩
  obtain ⟨e, u, p, m, he, -, hp, hm, hc⟩ := k σ
  generalize C₀ σ = C' at hc ⊢
  have w269817 : ∀ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), w732350 c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul (by omega : c ≤ σ) (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have w623771 : ∀ x ≤ e, card (w463224 N x) ≤ p := fun x a => (w074208 _ fun α h => w960985 ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have w187560 : card (w463224 N e) + card (Σ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), w463224 N (e - w732350 c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((w623771 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => w623771 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add (by omega) (Nat.mul_le_mul (v6 _ (by omega) _ (by omega)) (v6 _ (by omega) _ (by omega)))
  obtain ⟨H, hH⟩ := Finite.exists_le fun a : _ × _ => Real.exp (Height.logHeight₁ (w626225 (v458770 c G) (fun j => e - w732350 c d j) e a.1 a.2))
  obtain ⟨B, e2, r2⟩ := w833695 m _ _ K (w626225 (v458770 c G) (fun j => e - w732350 c d j) e) M (max 1 H) w187560 M0 (le_max_left _ _)
    (fun i j => w074002.mono (o.w988942 K _).1 ((hH (i, j)).trans (le_max_right _ _))) fun O h => by
    obtain ⟨G₀, rfl, rk⟩ := go O h
    rw [(v182749 _ G₀).2.2]
    refine v187697 O _ ?_
    rw [← (v182749 _ G₀).2.2]
    have hm := hom (c := c) o (G := w910061 (IsLocalRing.residue O) G₀) fun j => (IsHomogeneous.of_map (φ := G₀ j) O.subtype_injective (hG j)).map _
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    exact w244363 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (w007793 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, w269817 j⟩) ((v998734.v857391 o).1 rk) e (by omega) _
      (isHomogeneous_monomial _ (w097175.1 α.2))) e (isHomogeneous_monomial _ (w097175.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, w223984, y2⟩ := w566256 (c := C') (Sum.elim (fun a : Fin q × w463224 N d => (G a.1).coeff a.2.1) (Function.uncurry B)) (by
      have x1 := Nat.mul_le_mul (by omega : q ≤ m) ((w623771 d (by omega)).trans (by omega : p ≤ m))
      have w838305 := Nat.mul_le_mul (le_add_self.trans w187560) (le_self_add.trans w187560)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin q]
      omega)
  refine ⟨e, by omega, y, ⟨fun j => ⟨(hG j).totalDegree_le.trans (by omega), fun α => or_iff_not_imp_left.2 fun n =>
    w223984 (.inl (j, ⟨α, w097175.2 (by_contra fun z => n ((hG j).coeff_eq_zero z))⟩))⟩, fun l => ⟨_, fun j => ⟨(w626589 _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (v083616 _ γ).imp_right fun ⟨β, q⟩ => q ▸ w223984 (.inr (⟨j, β⟩, _))⟩, X_pow_eq_monomial.trans (w333840 _ _ (fun j => ⟨hom o hG j,
        Nat.sub_add_cancel ((w269817 j).trans (by omega))⟩) e2 ⟨.single l e, w097175.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun O h i => ?_⟩
  obtain z | ⟨a | a, z⟩ := y2 i
  · exact z ▸ O.zero_mem
  · obtain ⟨G₀, rfl, -⟩ := go O h
    exact Set.mem_of_eq_of_mem (z.symm.trans (coeff_map O.subtype (G₀ a.1) _)) ((G₀ a.1).coeff a.2.1).2
  · exact Set.mem_of_eq_of_mem z.symm ((r2 _ _).2 O h)
end w675311.C
