import P.M16721

set_option autoImplicit false
namespace w858682.w105255
open MvPolynomial w955610 E291425 Matrix w740347 w456828 w456828.C.w193593 w439130.V.w618655 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] w456828.w731930

theorem ht (al : w655437) (w959335 : w288750) (lo : w025473) (sp : w865545) (w733864 : w301542) (ms : w634230) : w527224 := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 w528889 w810407 bp f q0 w510753
  classical
  simp only [w362701] at f q0 w510753
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, w915672, w905775, w383179⟩ := w676138 al w959335 lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact w103851 al h g1 lam ((bp a).1 i) w810407 q0
      simpa only [w395293, map_one, div_one, elim_inr] using w103851 al h g1 lam (w956974 ((bp a).2 i) inl) (w180293 g.zero_le w313180) (by simp))
  choose k₀ w383179 using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    w383179 ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (w510753 _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (v594492 le_rfl).trans (w858843 g)
  have w139606 : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (w433651 8 g).trans ((w433651 _ _).trans (w433651 _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl w139606
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.v570375 (b.trans (w433651 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, v992012 g P → v992012 (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => w180293 (w139606.trans (w433651 _ _)) (w956974 b _), fun x m P => w595307 x m _ _ P⟩
  obtain ⟨w948981, w504786, w630743, w367541⟩ : ∃ w948981 w504786 : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, v992012 (T 3 G) (w948981 β) ∧ v992012 (T 3 G) (w504786 β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (w948981 β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (w504786 β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans w139606)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨w956974 (w180293 (w560616 3 0 ((a0 _ t).mul
      ((Le.mul (Le.v952775 (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (w499880 fun a i => (w283160 _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      w956974 (w180293 (w560616 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (w863732 (c2 β)).2) _⟩, fun x m β => ⟨w595307 x m _ _ _, w595307 x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.v570375 (b.trans (w433651 3 G))
  have w823203 : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.v570375 le_rfl
  have w694113 := (a3 0 (show e ≤ G by omega)).mul (w823203 0)
  obtain ⟨w482155, w627172, t1, t2, w748634⟩ : ∃ (w482155 : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (w627172 : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, v992012 (T 8 G) (w482155 a β k)) ∧
      (∀ a β i, v992012 (T 8 G) (w627172 a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (w504786 β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (w627172 a β i) ≠ 0) ∧ ∀ k, ev x m (w482155 a β k) / ev x m (w627172 a β i) =
          (ev x m (w948981 β) / ev x m (w504786 β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => w948981 β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => w504786 β ^ e * ρ (p a i) ^ e, fun a β k =>
      w180293 (w560616 3 3 ((w694113.add (a3 _ w139606)).add w694113.mono)) (w528888 (w528888 (w590029 (w630743 β).1 e) (w956974 ((bp a).2 k) _)) (w590029 (r1 w810407) e)),
      fun a β i => w180293 (w560616 2 3 (w694113.add w694113)) (w528888 (w590029 (w630743 β).2 e) (w590029 (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, w395293, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => w269440 _ _ _ _ _⟩⟩
  have w500984 := fun β => (w905775 β).2.trans (congrArg₂ (· / ·) (w367541 w _ β).1 (w367541 w _ β).2).symm
  have w271445 := fun β => div_ne_zero_iff.1 ((w500984 β).symm.trans_ne (w905775 β).1)
  obtain ⟨w040275, w559395, w223984, y2⟩ : ∃ w040275 w559395 : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, v992012 (T 8 G) (w040275 b) ∧ v992012 (T 8 G) (w559395 b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (w559395 b) ≠ 0) ∧ ev x m (w040275 b) / ev x m (w559395 b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => w180293 (g1.trans (w139606.trans (w433651 8 _))) (w727740 i)
    have b := w180293 (T 8 G).zero_le (w313180 (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, w684456]
  have w441057 : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨w042989, f1, f2⟩ : ∃ w042989 : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, v992012 (T 8 G) w042989 ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m w042989 ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (w948981 β) ≠ 0 ∧ ev x m (w504786 β) ≠ 0 :=
    ⟨_, w180293 (w560616 3 3 (((w823203 _).add (w823203 _)).add ((a3 _ w441057).mul ((w823203 _).add (w823203 _)))))
      (w528888 (w528888 (r1 (w528889 none)) (r1 w810407)) (w863732 fun β => w528888 (w630743 β).1 (w630743 β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, v992012 g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨w384365, map_zero _⟩]
  have w525859 : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E, _, _, m, N, s1, w314287, w966260, s2, w624511⟩ := w518428 al w959335 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim w042989 fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (w482155 _ none (k₀ c.1)) w040275) fun z => w482155 _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (w627172 _ none c.1.1.2) w559395) fun z => w627172 _ z.1 c.1.1.2)
    (w941040 h (w139606.trans (w433651 _ _))) (g1.trans (w139606.trans (w433651 _ _))) (w525859.trans (w560616 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine w560616 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans w139606)).mul Le.v952775).add Le.v952775))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact w560616 2 0 (((a0 _ w441057).mul (a0 _ (by omega))).add Le.v952775)) (by
      rintro (_ | a | i)
      exacts [f1, w180293 (w161764 le_rfl) (r1 (w528889 (some a))), w180293 (w161764 le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, w223984, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, w271445⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(w748634 _ _ _ _ _).1 (w271445 _).2 i.2, (w748634 _ _ _ _ _).1 (w271445 _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (w748634 _ _ _ _ _).1 (w271445 _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := w383179 i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (w748634 w _ _ _ _).2, ← w500984] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (w748634 w _ _ _ _).2, ← w500984, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear w905775 w383179 w500984 w271445 t1 t2 w630743 r1
  have σ : E →+* w687479 := (IsAlgClosed.lift : E →ₐ[ℚ] w687479)
  refine ⟨σ ∘ m ∘ inl, fun x y a => (r2 x (σ ∘ m) _).symm.trans (s2 _ σ x y (inl a)), fun x H y z hx => ?_⟩
  obtain ⟨ξ, x1, w838305⟩ : ∃ ξ : κ → E, (∀ i, (x i : E) = ξ i) ∧ ∀ P : MvPolynomial κ ℤ, ((aeval x P : ℚ) : E) = aeval ξ P :=
    ⟨_, fun _ => rfl, w191094 (Rat.castHom E) x⟩
  have w862646 : ∀ P, aeval (Sum.elim (fun i => (x i : w687479)) (σ ∘ m ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((w266514 σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : w687479) from _root_.funext fun i => (congrArg σ (x1 i)).symm.trans (map_ratCast σ _)]; rfl)).symm
  have w023185 : ∀ i, w901613.w168457 ![1, ξ i] ≤ H := fun i => ((congrArg w901613.w168457 (_root_.funext (Fin.forall_fin_two.2
    ⟨(map_one _).symm, (x1 i).symm⟩))).trans (w901613.w540021 (Rat.castHom E) ![1, x i])).trans_le (hx i)
  have H0 := (w901613.w779849 _).trans (hx (S 0))
  replace y : w440010 w ξ := fun P v => by rw [← w838305, y P v, Rat.cast_zero]
  replace z : ¬w536890 (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, by
    rwa [← aeval_rename, ← w838305, Rat.cast_eq_zero, aeval_rename] at v⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := v594492 le_rfl
  obtain ⟨v0, v1⟩ := w624511 ξ y fun v => z (w182240 v ((w161764 l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [w862646]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => w862646 (p a i), show v818239 (fun i => σ (ev ξ (m ∘ inl) (p a i))) = w901613.w168457 fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (w456828.C.w816299.w466653 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((w901613.w406690 _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    show w901613.w168457 (fun k => aeval x (s a k)) = w901613.w168457 fun k => aeval ξ (s a k) from
      (w901613.w540021 (Rat.castHom E) _).symm.trans (congrArg _ (_root_.funext fun k => w838305 (s a k)))]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((w367541 ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [w915672]; exact w684456 _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 E (.id E) ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (w748634 ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (w748634 ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => w301616 γ P w314287 (j := fun β => ev ξ m (w948981 β) / ev ξ m (w504786 β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, w901613.w214858, mul_zero]
    exact add_nonneg (w901613.w779849 _) (by positivity)
  obtain ⟨k, w450000⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (w948981 β) / ev ξ m (w504786 β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 w314287 (Function.ne_iff.2 ⟨k, w450000⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (w733864 E _ _ _ _ m (ξ ∘ S) u H
      (le_trans (b := G + G + (G + G)) (by omega) ((w560616 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl)))).trans (w433651 120 (T 8 G)))) s1 (fun β i => w180293 ((w433651 _ _).trans (w433651 _ _)) (c2 β i)) H0
      (fun i => w023185 _) (fun v => z (w182240 v ((v594492 l1).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (w367541 ξ m β).1 (w367541 ξ m β).2).trans (w743612 (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 w450000)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact w440264 γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨η, b⟩ := hβ ((w878349 P).comap (Rat.castHom E)) fun i b => (congrArg P (x1 i)).trans_le (t ⟨i, b⟩)
    exact ⟨η, by simpa only [w838305] using v574921 P (fun _ => Iff.rfl) b⟩
  have w747348 := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => w023185 i
  have w583709 : T 30 (T 120 (T 8 G)) + 3 * N ≤ W g := (w560616 2 160 ((Le.v570375 (v594492 l1)).add
    (Le.mul Le.v952775 (Le.v570375 (w161764 (w966260.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at w747348
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have w462446 := (Nat.cast_le (α := ℝ)).2 w583709
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at w462446
  linarith only [w747348, w462446]

end
end w858682.w105255
