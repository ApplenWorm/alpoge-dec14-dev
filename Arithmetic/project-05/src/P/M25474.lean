module
public import P.M99642
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open MvPolynomial Module w351061 w439130.V w439130.V.w618655

namespace w887329

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (w424165 hG _)

private theorem w324033 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (w016201 hG k b)

private theorem v708517 {G : ℕ → ℕ} (hG : w767388 G) {m a : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ 5 * m ^ 3 + (m ^ 3) ^ m) : a ≤ G^[2] m := by
  show a ≤ G (G m)
  have hX : (m + 2) ^ (m + 2) ≤ G m := hG.2 m
  have h3 : m ^ 3 ≤ G m := (Nat.pow_le_pow_left (by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hX)
  have w290392 : m ≤ G m := w424165 hG m
  have hX1 : 1 ≤ G m := by omega
  have w477127 : G m ≤ G m ^ G m := Nat.le_self_pow (by omega) _
  have w462571 : (m ^ 3) ^ m ≤ G m ^ G m :=
    (Nat.pow_le_pow_left h3 m).trans (Nat.pow_le_pow_right hX1 w290392)
  have w911673 : 6 ≤ (G m + 2) ^ 2 := by nlinarith
  calc a ≤ 6 * G m ^ G m := by linarith
    _ ≤ (G m + 2) ^ 2 * (G m + 2) ^ G m := Nat.mul_le_mul w911673 (Nat.pow_le_pow_left (by omega) _)
    _ = (G m + 2) ^ (G m + 2) := by rw [← pow_add, Nat.add_comm 2 (G m)]
    _ ≤ G (G m) := hG.2 _

private theorem w330391 {α : Type} {_ : DecidableEq α} (A B D E F : Finset α) (c : α) :
    (A ∪ B ∪ D ∪ {c} ∪ E ∪ F).card ≤ A.card + B.card + D.card + 1 + E.card + F.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _
  exact Finset.card_union_le _ _

private theorem w964552 {α β : Type} {_ : DecidableEq β} (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

private theorem w987449 {α β : Type} {_ : DecidableEq β} {s : Finset α} {f : α → β} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

private theorem w980322 {α : Type} {_ : DecidableEq α} {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Finset.mem_union

private theorem w173588 {G : ℕ → ℕ} (hG : w767388 G) (m : ℕ) : 2 * m + 1 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 m]

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, (w951798 (Option τ) (Option τ) g g' H 0).1 hg hb, he⟩

private theorem w702877 {G : ℕ → ℕ} {k m : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : w854558 (G (G^[k] m)) y x) : w854558 (G^[k + 1] m) y x := by
  rwa [Function.iterate_succ_apply']

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : w854558 g y 0 :=
  ⟨X none, X_ne_zero _, (w951798 (Option τ) (Option τ) 1 g (X none) 0).1 hg
    ((w951798 (Option τ) (Option τ) 1 g (X none) 0).2.2.1 none), by simp⟩

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : w854558 g y 1 := by
  have hL := w951798 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : v992012 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (w951798 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def v080867 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def w174005 (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := v080867 W (T₀.equivFin.symm s)

private theorem w590730 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    v812463 W (w037091 T₀ s) = w174005 W T₀ s :=
  Subtype.ext (by simp [v812463, w335607, w037091, w174005, v080867, v958394, h0 (T₀.equivFin.symm s)])

private theorem w100997 (W : ι → C) (i : ι) (h : W i ≠ 0) :
    v812463 W (Fintype.equivFin ι i).succ = v080867 W i :=
  Subtype.ext (by simp [v812463, w335607, v958394, h, v080867])

private theorem w631704 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (w174005 W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem w921950 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem w240544 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (w575453 : m ≤ g) (i : ι)
    (h : w854558 m (fun t : T₀ => W t) (W i)) : w854558 g (w174005 W T₀) (v080867 W i) := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => w152520 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (w951798 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 w575453
      ((w951798 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 w954584 _)
  · apply Subtype.val_injective
    rw [aeval_rename, w921950]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [w174005, v080867]

private def w328027 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) : w198150 where
  K := gen W
  τ := Fin T₀.card
  y := w174005 W T₀
  indep := w631704 W T₀ hind

private theorem w770456 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (w107538 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)))
    (w637352 : w798481.w360299 (w258928 W w107538) (w037091 T₀)) {m : ℕ} (hm : Fintype.card ι + 2 ≤ m)
    (β : Fin T₀.card → gen W) (hβ : ∀ i, w854558 (G^[4] m) (w174005 W T₀) (β i)) :
    w854558 (G^[7] m) (w174005 W T₀) ((w258928 W w107538).w965591 β) := by
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have w062960 : ∀ k, T₀.card ≤ G^[k] m := fun k => hT.trans (w016201 hG k m)
  have h2 : 2 ≤ G^[4] m := (by omega : 2 ≤ m).trans (w016201 hG 4 m)
  have w887369 : ∀ s, (w328027 W T₀ hind).w889322 (G^[4] m) fun l => w107538 s ((w328027 W T₀ hind).y l) := by
    intro s
    refine ⟨(Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (w062960 4),
      (Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (w062960 4), fun l => ?_⟩
    have h := w637352 l s
    change w107538 s (v812463 W (w037091 T₀ l)) = _ at h
    change w854558 _ (w174005 W T₀) (w107538 s (w174005 W T₀ l))
    rw [← w590730 W T₀ (fun t => hind.ne_zero t) l, h]
    split_ifs
    · exact w354289 _ h2
    · exact w568469 _ (by omega)
  have hD : ∀ i s, w854558 (G^[5] m) (w174005 W T₀) (w107538 s (β i)) := fun i s =>
    w702877 (hL.2.2.2.2.2.2.2.1 (w328027 W T₀ hind) (G^[4] m) (w107538 s) (β i) (w887369 s) (hβ i))
  have hI : ∀ i, w854558 (G^[5] m) (w174005 W T₀) (β i)⁻¹ := fun i =>
    w702877 (hL.1 (w328027 W T₀ hind) (G^[4] m) _ _ (hβ i) (hβ i)).2.2.2.1
  have hE : ∀ i s, w854558 (G^[6] m) (w174005 W T₀) (w107538 s (β i) / β i) := fun i s => by
    rw [div_eq_mul_inv]
    exact w702877 (hL.1 (w328027 W T₀ hind) (G^[5] m) _ _ (hD i s) (hI i)).2.1
  exact w702877 ((hL.2.1 (w328027 W T₀ hind) (G^[6] m) (Fin T₀.card)).2
    (Matrix.of fun i j => w107538 j (β i) / β i) (by simpa using w062960 6) fun i j => hE i j)

end w887329

namespace w887329

variable (S : w192698) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

private theorem w904455 {k K : Type} [Field k] [CommRing K] [Algebra k K] {r : ℕ} (t : k)
    (f : Fin (r + 1) → K) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval f (w607049.w809924 t q) = aeval (fun o => o.elim (algebraMap k K t) f) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [w607049.w809924]
  | add p q hp hq => simp_all [w607049.w809924]
  | mul_X p o hp => cases o <;> simp_all [w607049.w809924]

private theorem w245607 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) :
    w913216 2 (v812463 (v220501 θ lam y)) (w185648 S θ lam y j b l ε) := by
  classical
  let σ := Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)
  let e : Fin N × Fin (S.r + 1) → σ := fun w560522 => (Fintype.equivFin _ (some (Sum.inr w560522))).succ
  have hε : ((ε : ℕ) : ℤ).natAbs ≤ 2 ^ 0 := by
    have := ε.isLt
    simp only [Int.natAbs_natCast, pow_zero]
    omega
  have hC : v992012 0 (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := (w951798 σ σ 0 0 0 0).2.2.2.1 _ hε
  have w313712 : v992012 2 (1 : MvPolynomial σ ℤ) := by
    simpa using (w951798 σ σ 2 2 0 0).2.2.2.1 1 (by norm_num)
  by_cases h0 : y (j, l) = 0 ∨ y (j, b) = 0
  · have w984976 : w185648 S θ lam y j b l ε =
        aeval (v812463 (v220501 θ lam y)) (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := by
      apply Subtype.ext
      rcases h0 with h0 | h0 <;> simp [w185648, v779970, h0]
    exact ⟨MvPolynomial.C ((ε : ℕ) : ℤ), 1, (w951798 σ σ 0 2 _ 0).1 (by norm_num) hC, w313712, by simp,
      by rw [map_one, one_mul, w984976]⟩
  · push_neg at h0
    obtain ⟨hl, hb⟩ := h0
    have hxl : v812463 (v220501 θ lam y) (e (j, l)) = v779970 S θ lam y j l := w100997 _ _ hl
    have hxb : v812463 (v220501 θ lam y) (e (j, b)) = v779970 S θ lam y j b := w100997 _ _ hb
    have hb' : v779970 S θ lam y j b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hX : ∀ v : σ, v992012 1 (X v : MvPolynomial σ ℤ) := (w951798 σ σ 1 1 0 0).2.2.1
    have hCX : v992012 1 (MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)) : MvPolynomial σ ℤ) := by
      simpa using (w951798 σ σ 0 1 (MvPolynomial.C ((ε : ℕ) : ℤ)) (X (e (j, b)))).2.2.2.2.2.2.1 hC (hX _)
    refine ⟨X (e (j, l)) + MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)), X (e (j, b)),
      (w951798 σ σ 1 1 (X (e (j, l))) _).2.2.2.2.2.1 (hX _) hCX,
      (w951798 σ σ 1 2 (X (e (j, b))) 0).1 (by norm_num) (hX _), ?_, ?_⟩
    · rw [aeval_X, hxb]
      exact hb'
    · rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hxl, hxb]
      simp only [w185648, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      field_simp

private theorem w303392 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t) {m : ℕ}
    (w240261 : ∀ i, w854558 m (fun t : T₀ => v220501 θ lam y t) (v220501 θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1)) :
    w854558 (G^[2] m) (w174005 (v220501 θ lam y) T₀) (v779970 S θ lam y j l / v779970 S θ lam y j b) := by
  have w167635 : ∀ l, w854558 m (w174005 (v220501 θ lam y) T₀) (v779970 S θ lam y j l) := fun l =>
    w240544 _ T₀ le_rfl (some (.inr (j, l))) (w240261 _)
  have hinv : w854558 (G m) (w174005 (v220501 θ lam y) T₀) (v779970 S θ lam y j b)⁻¹ :=
    (hL.1 (w328027 _ T₀ hind) m _ _ (w167635 b) (w167635 b)).2.2.2.1
  rw [div_eq_mul_inv]
  exact w702877 (k := 1) (hL.1 (w328027 _ T₀ hind) (G m) _ _ (w968506 (w167635 l) (w424165 hG m)) hinv).2.1

private theorem w350892 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t) {m : ℕ}
    (w240261 : ∀ i, w854558 m (fun t : T₀ => v220501 θ lam y t) (v220501 θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1))
    (ε : Fin 2) : w854558 (G^[4] m) (w174005 (v220501 θ lam y) T₀) (w185648 S θ lam y j b l ε) := by
  have hq := w303392 S θ lam y hL hG T₀ hind w240261 j b l
  have hε : w854558 (G^[3] m) (w174005 (v220501 θ lam y) T₀) (((ε : ℕ) : ℤ) : gen (v220501 θ lam y)) :=
    w702877 ((hL.1 (w328027 _ T₀ hind) (G^[2] m) _ _ hq hq).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact (Nat.le_of_lt_succ ε.isLt).trans Nat.one_le_two_pow))
  have h : w854558 (G^[4] m) (w174005 (v220501 θ lam y) T₀)
      (v779970 S θ lam y j l / v779970 S θ lam y j b + (((ε : ℕ) : ℤ) : gen (v220501 θ lam y))) :=
    w702877 (hL.1 (w328027 _ T₀ hind) (G^[3] m) _ _ (w968506 hq (w424165 hG _)) hε).1
  rw [Int.cast_natCast] at h
  exact h

private theorem w324505 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) {g : ℕ} (hS : S.w534570 g θ)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t) {m : ℕ} (hgm : g ≤ m)
    (w240261 : ∀ i, w854558 m (fun t : T₀ => v220501 θ lam y t) (v220501 θ lam y i)) (j : Fin N) (b : Fin (S.r + 1))
    (i : Fin p) (l : Fin (S.r + 1)) :
    w854558 (G^[3] m) (w174005 (v220501 θ lam y) T₀) (w537644 S θ lam y hθ j b i l) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  choose q hqb w221290 using fun a => hD.2.2.2.2.2.2.2 a b l
  have w695476 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  let κ := Fin S.ω.g ⊕ Option (Fin (S.r + 1))
  let w : κ → gen (v220501 θ lam y) := Sum.elim (fun a => w114677 S θ lam y (i, a))
    fun o => o.elim (v961706 S θ lam y hθ) fun l' => v779970 S θ lam y j l' / v779970 S θ lam y j b
  let P : MvPolynomial κ ℤ := ∑ a, X (Sum.inl a) * rename Sum.inr (q a)
  have w220495 : ∀ a ∈ (Finset.univ : Finset (Fin S.ω.g)), v992012 (1 + g) (X (Sum.inl a) * rename Sum.inr (q a) :
      MvPolynomial κ ℤ) := fun a _ =>
    (w951798 κ κ 1 g (X (Sum.inl a)) (rename Sum.inr (q a))).2.2.2.2.2.2.1
      ((w951798 κ κ 1 1 0 0).2.2.1 _)
      ((w951798 (Option (Fin (S.r + 1))) κ g g (q a) 0).2.2.2.2.2.2.2.2.2.1 (hqb a) _)
  have hP0 : v992012 (1 + g + S.ω.g) P := by
    simpa using ((w951798 κ (Fin S.ω.g) (1 + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ w220495).1
  have w271595 : 1 + g + S.ω.g ≤ G^[2] m :=
    (by omega : 1 + g + S.ω.g ≤ 2 * m + 1).trans ((w173588 hG m).trans (w424165 hG _))
  have hP : v992012 (G^[2] m) P := (w951798 κ κ _ _ P 0).1 w271595 hP0
  have w313712 : v992012 (G^[2] m) (1 : MvPolynomial κ ℤ) := by
    simpa using (w951798 κ κ (G^[2] m) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have w304552 : m ≤ G^[2] m := w016201 hG 2 m
  have hw : ∀ v, w854558 (G^[2] m) (w174005 (v220501 θ lam y) T₀) (w v) := by
    rintro (a | _ | l')
    · exact w240544 _ T₀ w304552 (some (.inl (i, a))) (w240261 _)
    · exact w240544 _ T₀ w304552 none (w240261 _)
    · exact w303392 S θ lam y hL hG T₀ hind w240261 j b l'
  have w106157 : aeval w P = w537644 S θ lam y hθ j b i l := by
    apply Subtype.ext
    rw [w921950]
    simp only [P, map_sum, map_mul, aeval_X, aeval_rename]
    change _ = ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← w221290 a, w904455]
    refine congrArg₂ (· * ·) rfl (congrArg (fun f => aeval f (q a)) (funext fun o => ?_))
    cases o <;> simp [w, v961706, v779970]
  exact w702877 ((hL.2.1 (w328027 _ T₀ hind) (G^[2] m) κ).1 w _ hw ⟨P, 1, hP, w313712, by simp, by rw [map_one]; exact (one_mul _).trans w106157.symm⟩)

end w887329

open Classical w887329 in
theorem w775173 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) (S : w192698) (g : ℕ) (θ : S.k)
    (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w605702 : ∀ i, w536890 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.w402805 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t)
    (w240261 : ∀ i, w854558 m (fun t : T₀ => v220501 θ lam y t) (v220501 θ lam y i))
    (w107538 : Basis (Fin T₀.card) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (w637352 : w798481.w360299 (w258928 (v220501 θ lam y) w107538) (w037091 T₀)) :
    (frames S θ lam y w107538).card ≤ G^[20] m ∧
      (∀ β ∈ frames S θ lam y w107538, ∀ i, w913216 2 (w258928 (v220501 θ lam y) w107538).x (β i)) ∧
      Field.w133511 (G^[20] m) ((w258928 (v220501 θ lam y) w107538).x ∘ w037091 T₀) (v157218 S θ lam y hθ n w107538) := by
  have hc := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hm : 2 ≤ m := by omega
  have hr : S.r + 1 ≤ m := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans hgm
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have w271105 : N * (S.r + 1) ≤ m := by omega
  have hpg : p * S.ω.g ≤ m := by omega
  have w078760 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have w080558 : m * m * 2 ≤ m ^ 3 := by nlinarith
  have w144120 : (w223371 S θ lam y).card ≤ m ^ 3 := by
    unfold w223371
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc N * ((S.r + 1) * ((S.r + 1) * 2)) = N * (S.r + 1) * (S.r + 1) * 2 := by ring
      _ ≤ m * m * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul w271105 hr)
      _ ≤ m ^ 3 := w080558
  have hframes : (frames S θ lam y w107538).card ≤ (m ^ 3) ^ m := by
    unfold frames
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left w144120 _).trans (Nat.pow_le_pow_right (by positivity) hT)
  have w739633 : ∀ k ≤ 20, G^[k] m ≤ G^[20] m := fun k hk => w324033 hG hk m
  have hx : (w258928 (v220501 θ lam y) w107538).x ∘ w037091 T₀ = w174005 (v220501 θ lam y) T₀ :=
    funext (w590730 _ T₀ fun t => hind.ne_zero t)
  have hmem : ∀ β ∈ frames S θ lam y w107538, ∀ i, ∃ j b l ε, w185648 S θ lam y j b l ε = β i := by
    intro β hβ i
    unfold frames at hβ
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hβ).1 i
    unfold w223371 at h
    obtain ⟨q, -, hq⟩ := w987449.1 h
    exact ⟨_, _, _, _, hq⟩
  refine ⟨(v708517 hG hm (by linarith [hframes])).trans (w739633 2 (by norm_num)), fun β hβ i => ?_, ?_, ?_⟩
  · obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
    rw [← h]
    exact w245607 S θ lam y j b l ε
  · refine (v708517 hG hm ?_).trans (w739633 2 (by norm_num))
    unfold v157218
    refine (w330391 _ _ _ _ _ _).trans (le_trans (b := m ^ 3 + m ^ 3 + m + 1 + m + (m ^ 3) ^ m) ?_ ?_)
    · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add w144120 ?_)
        ((w964552 _ _).trans ?_)) 1) ((w964552 _ _).trans ?_)) ((w964552 _ _).trans hframes)
      · by_cases hg0 : S.ω.g = 0
        · haveI : IsEmpty (Fin S.ω.g) := ⟨fun a => by have := a.isLt; omega⟩
          refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by omega)
          obtain ⟨q, -, rfl⟩ := w987449.1 ha
          obtain ⟨q', -, rfl⟩ := w987449.1 hb
          apply Subtype.ext
          simp [w537644]
        · have hp : p ≤ m := (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hg0)).trans hpg
          refine (w964552 _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          calc N * ((S.r + 1) * (p * (S.r + 1))) = N * (S.r + 1) * (S.r + 1) * p := by ring
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul w271105 hr) hp
            _ = m ^ 3 := by ring
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans w271105
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hpg
    · have h1 : 1 ≤ m ^ 3 := by omega
      linarith
  · rw [hx]
    intro v w573381
    unfold v157218 at w573381
    rcases w980322.1 w573381 with w573381 | w573381
    swap
    · obtain ⟨β, hβ, rfl⟩ := w987449.1 w573381
      refine w968506 (w770456 hL hG _ T₀ hind w107538 w637352 hcard β fun i => ?_) (w739633 7 (by norm_num))
      obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
      rw [← h]
      exact w350892 S θ lam y hL hG T₀ hind w240261 j b l ε
    rcases w980322.1 w573381 with w573381 | w573381
    swap
    · obtain ⟨ia, -, rfl⟩ := w987449.1 w573381
      exact w240544 _ T₀ (w016201 hG 20 m) (some (.inl ia)) (w240261 _)
    rcases w980322.1 w573381 with w573381 | w573381
    swap
    · obtain rfl := Finset.mem_singleton.1 w573381
      exact w240544 _ T₀ (w016201 hG 20 m) none (w240261 none)
    rcases w980322.1 w573381 with w573381 | w573381
    swap
    · obtain ⟨j, -, rfl⟩ := w987449.1 w573381
      have h1 : w854558 m (w174005 (v220501 θ lam y) T₀) 1 := w354289 _ hm
      have hn : w854558 (G^[1] m) (w174005 (v220501 θ lam y) T₀) (((n j : ℕ) : ℤ) : gen (v220501 θ lam y)) :=
        w702877 (k := 0) ((hL.1 (w328027 _ T₀ hind) m _ _ h1 h1).2.2.2.2.2 _ (by
          rw [Int.natAbs_natCast]
          exact ((hy j).2.1.trans hgm).trans (Nat.lt_two_pow_self (n := m)).le))
      have h := w702877 (k := 1) (hL.1 (w328027 _ T₀ hind) (G^[1] m) _ _ hn hn).2.2.2.1
      rw [Int.cast_natCast] at h
      exact w968506 h (w739633 2 (by norm_num))
    rcases w980322.1 w573381 with w573381 | w573381
    · unfold w223371 at w573381
      obtain ⟨q, -, rfl⟩ := w987449.1 w573381
      exact w968506 (w350892 S θ lam y hL hG T₀ hind w240261 _ _ _ _) (w739633 4 (by norm_num))
    · obtain ⟨q, -, rfl⟩ := w987449.1 w573381
      exact w968506 (w324505 S θ lam y hL hG hS hθ T₀ hind hgm w240261 _ _ _ _) (w739633 3 (by norm_num))

end w387988.w430892.w870462
