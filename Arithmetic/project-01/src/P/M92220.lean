import P.M36587
import P.M54753
import P.M84149
import P.M07212
set_option autoImplicit false

noncomputable section
namespace w258468.w824401
open GT w803620.w824401
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval eval)

theorem v668078 (w676138 : w803620.w846000) (w537204 : w341306.w618655.w087046) (rel : w258468.w243048) (w413370 : w258468.w989175) (w162415 : w258468.w290664) : w341306.w618655.w686899 fun σ C => σ ≤ C ∧ w803620.w558999 fun k _ =>
    ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), w803620.v893965.v468098 σ X →
      (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → v752461 σ k W → Nonempty (W →ₐ[k] L) →
      ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
        (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b := by
  obtain ⟨r, cr, hr⟩ := rel
  obtain ⟨u, w144888, hu⟩ := w413370
  have ci : Computable fun σ : ℕ => σ := Computable.id
  have cn : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  obtain ⟨ω, w923813, hω⟩ : ∃ ω : ℕ → ℕ, Computable ω ∧ ∀ σ, (σ + 2) * (σ + 1) ^ 2 ≤ ω σ :=
    ⟨_, ((w537204 _ _).2 ((w537204 _ _).2 ci (cn 2)).1 ((w537204 _ _).2 ((w537204 _ _).2 ci (cn 1)).1 (cn 2)).2.2.1).2.1, fun _ => le_rfl⟩
  obtain ⟨c, cc, hc⟩ : ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, c σ = u (σ + ω σ + r σ) :=
    ⟨_, w144888.comp ((w537204 _ _).2 ((w537204 _ _).2 ci w923813).1 cr).1, fun _ => rfl⟩
  obtain ⟨C, w591178, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, σ ≤ C σ ∧ c σ ≤ C σ ∧ (c σ + 1) ^ σ ≤ C σ :=
    ⟨_, ((w537204 _ _).2 ((w537204 _ _).2 ci cc).1 ((w537204 _ _).2 ((w537204 _ _).2 cc (cn 1)).1 ci).2.2.1).1, fun _ =>
      ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩⟩
  refine ⟨C, w591178, fun σ => ⟨(hC σ).1, ?_⟩⟩
  rintro k _ _ _ L W _ _ _ _ N hN X ξ cut gp w504903 ⟨n, z, D, m, g, tb, w293545, m0, w499361, w586492, r1, r2⟩ ⟨j₀⟩
  have hu' := hu (σ + ω σ + r σ) N (by omega) (ω σ) (by omega)
  rw [← hc] at hu'
  obtain ⟨a, a1, a2⟩ : ∃ a : Fin σ → MvPolynomial (Fin N) k, (∀ i, (a i).totalDegree ≤ σ) ∧ ∀ i, ∃ l, a l = MvPolynomial.X i :=
    ⟨fun i => if h : i.1 < N then MvPolynomial.X ⟨i, h⟩ else 0, fun i => by
      beta_reduce
      split_ifs
      · rw [MvPolynomial.totalDegree_X]; exact i.pos
      · simp, fun i => ⟨⟨i, i.2.trans_le hN⟩, dite_eq_left i.2⟩⟩
  have w072722 := hr σ k N hN X L ξ a 1 cut gp a1 (by simp)
  have sl : w803620.v657442 k ξ ≤ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ (1 : MvPolynomial (Fin N) k)) :=
    Submodule.span_mono (range_subset_iff.2 fun i => by
      obtain ⟨l, hl⟩ := a2 i
      exact ⟨l, by simp [hl]⟩)
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ w803620.v021549 k W) ∧ ∃ d ≠ (0 : L), ∀ g ∈ w803620.w392597 D (ω σ),
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ c σ ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, w357546, w582664, w425015, h⟩ := pull w676138 (fun O o => w803620.w695254.w271831 O o _) ξ w504903 tb w293545
    have cd : Fintype.card ι ≤ N := by
      choose f hf using fun s => w582664 (Set.mem_range_self s)
      have := Fintype.card_le_of_injective f fun a b h => w357546.tb.1.injective (by rw [← hf, ← hf, h])
      rwa [Fintype.card_fin] at this
    obtain ⟨d, d0, hd⟩ := hu' k L w357546.fg ι y E w357546 ξ w582664 w504903 fun θ hθ => opt w357546.tb θ fun s e w173738 => by
      have ce := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_option] at ce
      obtain ⟨A, w277002, w747348, w583709⟩ := w072722 s (by rw [Fintype.card_fin]; omega) _ (fun i => sl (by
        show Option.elim (e i) θ y ∈ _
        rcases e i with _ | s
        · exact hθ
        · exact Submodule.subset_span (w582664 ⟨s, rfl⟩))) w173738
      exact ⟨A, w277002, w747348.trans (Nat.le_add_left _ _), w583709⟩
    refine ⟨⟨nN, w108644 (K := L) tb (w803620.w695254.w440264 (w535932 _ w357546.fg))⟩, d * φ ^ ω σ, mul_ne_zero d0 (pow_ne_zero _ w425015), fun g hg => ?_⟩
    obtain ⟨P, p, q⟩ := w877684 ξ _ _ (hd _ (h _ g (v675756 (w803620.w106561.1 hg))))
    exact ⟨P, p, q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, d₀, d0, h0⟩ := key j₀
  have w357546 : w803620.w387038 z D := ⟨fg, tb, fun a b => congrFun (congrFun w293545 a) b⟩
  have gen := w162415 k W fg (Fin n) z D w357546 w281695 m m0 ⟨Fin n, inferInstance, _, z, D, w357546, g, w586492, w522893 r1 r2⟩ (ω σ) (by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)).trans (hω σ))
  obtain ⟨f1, f2⟩ := w136602 _ j₀ d0 h0
  obtain ⟨s, g₀, hs, hg, w731930⟩ := w553143 (w803620.w392597 D (ω σ)) (f2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hN).trans (hC σ).2.2)) gen
  refine ⟨_, w731930, fun j => ?_⟩
  obtain ⟨-, d, d1, h⟩ := key j
  choose P p1 p2 using h
  refine ⟨fun i => P _ (hs i), P _ hg, fun i => (p1 _ _).trans (hC σ).2.1, (p1 _ _).trans (hC σ).2.1, fun i => ?_⟩
  beta_reduce
  rw [p2, p2, mul_div_mul_left _ _ d1, map_div₀]

theorem v404459 (w676138 : w803620.w846000) (w537204 : w341306.w618655.w087046) (rel : w258468.w243048) (w413370 : w258468.w989175) (w162415 : w258468.w290664) : w258468.w106277 := by
  obtain ⟨C, w591178, h⟩ := v668078 w676138 w537204 rel w413370 w162415
  refine ⟨C, w591178, fun σ => ?_⟩
  rintro k _ _ _ N hN X cut ⟨L, _, _, ξ, W, gp, le, ne, lv⟩
  obtain ⟨K, w005195, w504903, ev⟩ := v940843 (k := k) ξ
  have le' : W ≤ K := le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    rw [← MvPolynomial.aeval_X (R := k) ξ i, ← ev]
    exact Subtype.property _))
  have w280975 : ∀ P, aeval w005195 P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨w, w731930, hw⟩ := (h σ).2 k K W N hN X w005195 cut w280975 w504903 lv ⟨IntermediateField.inclusion le'⟩
  obtain ⟨a, b, a1, w747348, e⟩ := hw (IntermediateField.inclusion le')
  obtain ⟨n, z, D, m, g, tb, w293545, m0, w499361, r⟩ := lv
  refine ⟨L, _, _, ξ, a, b, W, gp, a1, w747348, ?_, ne, n, z, D, m, g, tb, w293545, m0, w499361.trans (h σ).1, r⟩
  have q := congrArg IntermediateField.lift w731930
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp] at q
  refine q.symm.trans (congrArg (fun x => adjoin k (range x)) (funext fun i => ?_))
  rw [← ev, ← ev]
  exact congrArg Subtype.val (e i)
end w258468.w824401
