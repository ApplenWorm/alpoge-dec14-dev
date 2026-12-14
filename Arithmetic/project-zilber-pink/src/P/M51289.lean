module

public import P.M08508
public import P.M52545
public import P.M06101
public import P.M95264

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.w532403
open w357961 w903466 w357961.w080701

section

variable {K : Type} [Field K] (W : w058570 K) {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem w997415 : w848504 {x : W.M.F | x.v463997 = 0} where
  zero := w560912.w745794
  smul c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [w560912.w064075, hx, mul_zero]
  box x hx y hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [w560912.w115079, hx, hy, add_zero]

theorem w339229 {Δ : ι → Type} (Z : ∀ j, w131897 → Γ j) (Z' : ∀ j, w131897 → Δ j) {φ : ℝ}
    (hφ : ∀ j, dist (w851296 W (Z j)) (w851296 W (Z' j)) ≤ φ) (t : ι → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ j, t j ≤ s₀) :
    dist (w392675 W Z t) (w392675 W Z' t) ≤ Fintype.card ι * s₀ * φ := by
  unfold w392675
  refine (w121177 Finset.univ _ _).trans ?_
  have w220495 : ∀ j, dist (t j • w851296 W (Z j)) (t j • w851296 W (Z' j)) ≤ s₀ * φ := by
    intro j
    rw [w903466.v039638]
    have w579870 : 0 ≤ dist (w851296 W (Z j)) (w851296 W (Z' j)) := dist_nonneg
    have w082701 : (t j : ℝ) ≤ s₀ := by exact_mod_cast hs j
    have w846707 : (0 : ℝ) ≤ t j := (t j).2
    nlinarith [hφ j]
  calc ∑ j ∈ Finset.univ, dist (t j • w851296 W (Z j)) (t j • w851296 W (Z' j))
      ≤ ∑ j ∈ Finset.univ, ((s₀ : ℝ) * φ) := Finset.sum_le_sum fun j _ => w220495 j
    _ = Fintype.card ι * s₀ * φ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem w964176 {A : v746865} {Δ : ι → Type} (Z : ∀ j, w131897 → Γ j) (Z' : ∀ j, w131897 → Δ j)
    (hP : w380137 fun j => v908891 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    w392675 A.tow058570 (fun j => v908891 (Z j) (Z' j)) t = w392675 A.tow058570 Z t ⊞₂ w392675 A.tow058570 Z' t := by
  classical
  let x : ∀ y : ι ⊕ ι, A.M.F := fun y => Sum.rec (motive := fun _ => A.M.F)
    (fun j => t j • w851296 A.tow058570 (Z j)) (fun j => t j • w851296 A.tow058570 (Z' j)) y
  have hx : ∀ y, w521195 (x y) ∧ v050344 (Sum.rec (motive := fun x => w131897 → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      refine ⟨w518011 ?_, (w140289 _).1.smul _ _ (w866599 (hi j).1)⟩
      rw [w560912.w064075, show w560912.v463997 (w851296 A.tow058570 (Z j)) = 0 from
        (A.tow058570.w292090 (w437213 (hi j).1)).1, mul_zero]
    | inr j =>
      refine ⟨w518011 ?_, (w140289 _).1.smul _ _ (w866599 (hi j).2.1)⟩
      rw [w560912.w064075, show w560912.v463997 (w851296 A.tow058570 (Z' j)) = 0 from
        (A.tow058570.w292090 (w437213 (hi j).2.1)).1, mul_zero]
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (w935828 hP hi) hx
  unfold w392675
  have hb := w209780.w761187 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine w660159 fun j _ => ?_
  show t j • w851296 A.tow058570 (v908891 (Z j) (Z' j)) =
    t j • w851296 A.tow058570 (Z j) ⊞₂ t j • w851296 A.tow058570 (Z' j)
  rw [(w878789 (hi j)).1, w658576]

theorem w326889 {A : v746865} (Z : ∀ j, w131897 → Γ j) (w512847 : w380137 Z) (t : ι → ℝ≥0) :
    w950391 A (w392675 A.tow058570 Z t) := by
  classical
  obtain ⟨g, I, hI, w578199⟩ := w512847.w731748
  have w399197 : g • w392675 A.tow058570 Z t = w392675 A.tow058570 (fun j => w205776 g (Z j)) t := by
    unfold w392675
    rw [w093033]
    refine w660159 fun j _ => ?_
    rw [w027568, w700113 g (w512847.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : w142571 v642603) (J : Finset v642603), p.w892331 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      A.F p = (l.map fun j => t j • w851296 A.tow058570 (w205776 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨w142571.v665726, ∅, w142571.w413883, fun _ _ => Finset.disjoint_empty_left _, A.tow058570.w646749⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, w513829, w675870⟩ := ih (List.nodup_cons.1 hnd).2
      have ha : a ∉ l := (List.nodup_cons.1 hnd).1
      have hJ' : ∀ j, j ∉ a :: l → Disjoint J (I j) := fun j hj => w513829 j fun h => hj (List.mem_cons_of_mem _ h)
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, hJ', ?_⟩
        rw [List.map_cons, List.foldr_cons, h0, w903466.v720974, w305512, w675870]
      · have hon : (w142571.F (Setoid.ker (w205776 g (Z a)))).w892331 (I a) :=
          w142571.w861120 ((w736670).1 (w578199 a))
        have w217079 : (0 : ℝ) < t a := lt_of_le_of_ne (t a).2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        have w890153 := hon.v563462 w217079
        have hd : Disjoint (I a) J := (w513829 a ha).symm
        refine ⟨((w142571.F (Setoid.ker (w205776 g (Z a)))).v563462 (t a)).add p, I a ∪ J, w890153.add hp hd, ?_, ?_⟩
        · intro j hj
          have w110581 : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
          exact Finset.disjoint_union_left.2 ⟨hI w110581, hJ' j hj⟩
        · rw [A.tow058570.add _ _ _ _ w890153 hp hd, A.tow058570.scale _ _ h0 ⟨I a, hon⟩, w675870,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, w675870⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have w618899 : p.v818032 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, w618899.move (g⁻¹).2, ?_⟩
  rw [← w515599 (W := A.tow058570) g⁻¹ w618899, w675870]
  have : w392675 A.tow058570 (fun j => w205776 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • w851296 A.tow058570 (w205776 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← w399197, inv_smul_smul]

end

variable {A : v746865}

end w883580.w532403
