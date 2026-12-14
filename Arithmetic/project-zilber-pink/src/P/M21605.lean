module
public import P.M51289
public import P.M59638
public import P.M19620
public import P.M77058

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem w964176 {h : v166225 L} {Δ : ι → Type} (Z : ∀ j, w131897 → Γ j) (Z' : ∀ j, w131897 → Δ j)
    (hP : w380137 fun j => v908891 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    w392675 h.W (fun j => v908891 (Z j) (Z' j)) t = w392675 h.W Z t ⊞₂ w392675 h.W Z' t := by
  classical
  haveI := h.toExt.w175832
  have hc := Ext.w038301 h.toExt
  let x : ∀ y : ι ⊕ ι, h.W.M.F := fun y => Sum.rec (motive := fun _ => h.W.M.F)
    (fun j => t j • w851296 h.W (Z j)) (fun j => t j • w851296 h.W (Z' j)) y
  have hx : ∀ y, w521195 (x y) ∧ v050344 (Sum.rec (motive := fun x => w131897 → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      exact ⟨hc.2.2 _ _ (w090610 (w437213 (hi j).1)), (w140289 _).1.smul _ _ (w866599 (hi j).1)⟩
    | inr j =>
      exact ⟨hc.2.2 _ _ (w090610 (w437213 (hi j).2.1)), (w140289 _).1.smul _ _ (w866599 (hi j).2.1)⟩
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (w935828 hP hi) hx
  unfold w392675
  have hb := w209780.w761187 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine w660159 fun j _ => ?_
  show t j • w851296 h.W (v908891 (Z j) (Z' j)) = t j • w851296 h.W (Z j) ⊞₂ t j • w851296 h.W (Z' j)
  rw [(w878789 (hi j)).1, w658576]

theorem w326889 {h : v166225 L} (Z : ∀ j, w131897 → Γ j) (w512847 : w380137 Z) (t : ι → ℝ≥0) :
    w950391 h (w392675 h.W Z t) := by
  classical
  obtain ⟨g, I, hI, w578199⟩ := w512847.w731748
  have w399197 : g • w392675 h.W Z t = w392675 h.W (fun j => w205776 g (Z j)) t := by
    unfold w392675
    rw [w093033]
    refine w660159 fun j _ => ?_
    rw [w027568, w700113 g (w512847.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : w142571 v642603) (J : Finset v642603), p.w892331 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j => t j • w851296 h.W (w205776 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨w142571.v665726, ∅, w142571.w413883, fun _ _ => Finset.disjoint_empty_left _, h.W.w646749⟩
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
        · rw [h.W.add _ _ _ _ w890153 hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, w675870,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, w675870⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have w618899 : p.v818032 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, w618899.move (g⁻¹).2, ?_⟩
  rw [← w515599 (W := h.W) g⁻¹ w618899, w675870]
  have : w392675 h.W (fun j => w205776 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • w851296 h.W (w205776 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← w399197, inv_smul_smul]

end

variable {h : v166225 L}

end w883580.Field.v690086
