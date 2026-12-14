import P.M10371

noncomputable section

namespace w439130.w618655.w459385

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open scoped Classical

variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem w577522 {P : Type} [v074912 P] (n₀ n₁ : P → ℕ) : w133511 fun π => v673867 (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (w733139.const 5).v558824 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_five⟩

variable (H : w013036)
include H

theorem v757872 {r N : Γ.P → ℕ} {f} (P : w618655.w544233 Γ C X s b) (hr : w733139 r) (hN : w733139 N)
    (hf : w765830 Γ C (fun π => Fin (r π)) f) : v282432 Γ fun π x => ∃ J : Fin (r π) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, w664351 (X π x) (C π x).z (J j) (f π x i) = if i = j then 1 else 0 := by
  refine v282432.congr ?_ fun π x => w352108 _ _ _ _ _
  refine H.defs.w342952 (.fin hr) fun Γ₁ ρ₁ j => ?_
  have N₁ := hN.comp ρ₁.w050328
  refine H.defs.w568832 (.v227210 (w203632 N₁) (.v227210 (w203632 N₁) (w203632 N₁))) fun Γ₂ ρ₂ t => ?_
  have N₂ := N₁.comp ρ₂.w050328
  have P₂ := pull (pull P ρ₁) ρ₂
  have t₁ := w656194 N₂ fun π => (t π).1
  have t₂ := w656194 N₂ fun π => (t π).2.1
  have t₃ := w656194 N₂ fun π => (t π).2.2
  refine H.defs.and (H.defs.not (w599496 H P₂ (H.w780666.nat t₁)))
    (H.defs.w342952 (.fin ((hr.comp ρ₁.w050328).comp ρ₂.w050328)) fun w753440 w803245 i => ?_)
  exact H.w780666.eq (w633186 H (pull P₂ w803245) (t₁.comp w803245.w050328) (t₂.comp w803245.w050328) (t₃.comp w803245.w050328)
    (((hf.pull ρ₁).pull ρ₂).v601682 w803245 i)) (H.w780666.nat ((w733139.const 1).v558824 fun π => by split_ifs <;> simp))

theorem v022429 {N : Γ.P → ℕ} (P : w618655.w544233 Γ C X s b) (hN : w733139 N) : v282432 Γ fun π x =>
    ∃ (j : Fin 2) (l l' : ℕ), l ≤ N π ∧ l' ≤ N π ∧ (X π x).x = l' + ((C π x).z j - l)⁻¹ := by
  refine v282432.congr (R := fun π x => ∃ t : Fin 2 × Fin (N π + 1) × Fin (N π + 1),
    (X π x).x = (t.2.2 : ℕ) + ((C π x).z t.1 - (t.2.1 : ℕ))⁻¹) ?_ fun π x =>
      ⟨fun ⟨j, l, l', h, h', e⟩ => ⟨(j, ⟨l, Nat.lt_succ_of_le h⟩, ⟨l', Nat.lt_succ_of_le h'⟩), e⟩,
        fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.1.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩
  refine H.defs.w568832 (.v227210 (.const _) (.v227210 (w203632 hN) (w203632 hN))) fun Γ' ρ t => ?_
  have c := P.cur.pull ρ
  have N' := hN.comp ρ.w050328
  exact H.fn.eq c (P.x.pull ρ) (H.fn.add c (H.fn.nat c (w656194 N' fun π => (t π).2.2)) (H.fn.inv c
    (H.fn.sub c (H.fn.gen (fun π => (t π).1) c) (H.fn.nat c (w656194 N' fun π => (t π).2.1)))))

theorem v144756 {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} (P : w618655.w544233 Γ C X s b)
    (hg : w733139 g) (h₀ : w733139 n₀) (h₁ : w733139 n₁) (hN : w733139 N)
    (he : w765830 Γ C (fun π => w710469 (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) :
    v282432 Γ fun π x => v414455 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x) := by
  have ne : v282432 Γ fun π x => ∀ i, b π x i ≠ 0 :=
    H.defs.w342952 (.fin P.card) fun _ ρ i => H.w780666.ne (P.w715738.v601682 ρ i) H.w780666.zero
  have bs : v282432 Γ fun π x => ∀ w : v673867 (n₀ π) (n₁ π), v359387 (X π x) w (e π x w) ∧
      ∃ J : Fin (dim (g π) w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, w664351 (X π x) (C π x).z (J j) (e π x w i) = if i = j then 1 else 0 := by
    refine H.defs.w342952 (w577522 n₀ n₁) fun Γ' ρ w => ?_
    have hw : w733139 fun π => ((w π).1 : ℕ) := (((((w733139.const 2).mul h₀).add h₁).add (.const 2)).comp ρ.w050328).v558824
      fun π => w112956 (w π).2
    have hr : w733139 fun π => dim (g (ρ.par π)) (w π) := ((w733139.const 2).mul hw).v121055.mul (hg.comp ρ.w050328).v121055
    have hf : w765830 Γ' (ρ.v539520 C) (fun π => Fin (dim (g (ρ.par π)) (w π))) fun π x => e _ (ρ.pt x) (w π) :=
      w765830.intro fun Γ'' ρ' i => (he.pull ρ).v601682 ρ' fun π => ⟨w _, i π⟩
    exact H.defs.and (v469795 H (pull P ρ) hw hr hf) (v757872 H (pull P ρ) hr (hN.comp ρ.w050328) hf)
  refine (H.defs.and (H.defs.pure fun π => 2 ≤ g π ∧ 2 ≤ n₀ π ∧ 2 ≤ n₁ π) (H.defs.and (H.pl.w236986 P.cur hg)
    (H.defs.and (v022429 H P hN) (H.defs.and (v248312 H P) (H.defs.and ne (H.defs.and
      (w253013 H (w := fun π => 2 * n₀ π + n₁ π + 1) P hN) bs)))))).congr fun π x => ?_
  exact ⟨fun h => ⟨h.low, h.w236986, h.x, h.branch, h.ne, h.w253013.1, fun w => h.basis w w.2⟩,
    fun ⟨a, a', c, d, d', f, f'⟩ => ⟨a, a', c, d, d', ⟨f, le_rfl⟩, fun w hw => f' ⟨w, hw⟩⟩⟩

theorem w862677 {g n₀ n₁ N : Γ.P → ℕ}
    {R : ∀ π x, Frame ℂ (C π x).K → (w710469 (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} (hC : w628217 Γ C) (hs : w733139 s)
    (hb : w431947 Γ (fun π => Fin (s π)) b) (hg : w733139 g) (h₀ : w733139 n₀) (h₁ : w733139 n₁) (hN : w733139 N)
    (hR : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.v539520 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.v539520 C π x).K),
      (w490344 Γ' (ρ.v539520 C) fun π x => (X π x).x) → (w765830 Γ' (ρ.v539520 C)
        (fun π => w710469 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, v414455 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.v539520 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → v282432 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) :
    v282432 Γ fun π x => ∃ X e, v414455 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
      R π x X fun j => e j.1 j.2 := by
  refine v282432.congr (R := fun π x => ∃ X, ∃ f : w710469 (g π) (n₀ π) (n₁ π) → (C π x).K,
    v414455 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) (v169393 f) ∧ R π x X fun j => v169393 f j.1 j.2) ?_
    fun π x => exists_congr fun X => ⟨fun ⟨e, h, r⟩ => ⟨_, w610581 h, by simpa only [w421061] using r⟩,
      fun ⟨f, h⟩ => ⟨_, h⟩⟩
  refine H.fn.w719448 N hC hN (fun π x X h => ⟨X, ?_, h⟩) fun Γ₁ ρ₁ X hX => ?_
  · obtain ⟨f, h, -⟩ := h
    rw [w445574 H.w668302]
    exact (Nat.le_add_right _ _).trans h.card
  have P₁ : w618655.w544233 Γ₁ (ρ₁.v539520 C) X (fun π => s (ρ₁.par π)) fun _ x => b _ (ρ₁.pt x) :=
    ⟨hC.pull ρ₁, hX, hs.comp ρ₁.w050328, hb.pull ρ₁⟩
  have w236842 : w733139 fun π => (2 * n₀ π + n₁ π + 2) * (2 * g π + 2 * N π) := by fun_prop
  refine H.fn.ex _ P₁.cur (w236842.comp ρ₁.w050328) (fun π x f h => ⟨f, w573645 H.w668302 H.form h.1, h⟩)
    fun Γ₂ ρ₂ f hf => ?_
  have P₂ := pull P₁ ρ₂
  have t := ρ₁.w050328.comp ρ₂.w050328
  have hf' : w765830 Γ₂ (ρ₂.v539520 (ρ₁.v539520 C)) (fun π => w710469 (g (ρ₁.par (ρ₂.par π))) (n₀ (ρ₁.par (ρ₂.par π)))
      (n₁ (ρ₁.par (ρ₂.par π)))) fun π x j => v169393 (f π x) j.1 j.2 := by simpa only [w421061] using hf
  refine H.defs.w007362 (v144756 H (e := fun π x => v169393 (f π x)) P₂ (hg.comp t) (h₀.comp t) (h₁.comp t) (hN.comp t)
    hf') fun w753440 w803245 h => ?_
  exact hR w753440 ((w803245.trans ρ₂).trans ρ₁) (fun π x => X _ (ρ₂.pt (w803245.pt x))) (fun π x => v169393 (f _ (w803245.pt x)))
    (P₂.x.pull w803245) (hf'.pull w803245) h

end w439130.w618655.w459385

namespace w439130.w618655

open w459385

theorem w771215 : w698761 := fun O H =>
  { model := v452872 H
    branch := v248312 H
    exact := w985502 H
    w623496 := w410009 H
    w253013 := w253013 H
    basis := v469795 H
    pair := w552807 H O.val
    fixed := v144756 H
    w862677 := w862677 H
    w277042 := w277042 H }

end w439130.w618655
