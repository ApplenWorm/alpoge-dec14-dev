module

public import P.M19124
public import P.M08298
public import P.M21759
public import P.M59365
public import P.M70864
public import P.M48550
public import P.M01095
public import P.M62551
public import P.M28661
public import P.M44795
public import P.M94947
public import P.M10674
public import P.M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w398332

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w047857 w920300.Filter

def up {κ m k : ℕ} (w815056 : k ≤ m) (β : w536022 κ k) : w536022 κ m :=
  (β.1, ⟨β.2, Nat.lt_of_lt_of_le β.2.isLt (Nat.succ_le_succ w815056)⟩)

section Helpers

variable {w : w883580.w178017} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q']

private def v105279 (α : w536022 κ m) (h : (α.2 : ℕ) ≤ k) : w536022 κ k := (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩)

private theorem w581928 (w815056 : k ≤ m) : Function.Injective (up (κ := κ) w815056) := by
  intro i j hij
  simp only [up, Prod.mk.injEq, Fin.mk.injEq] at hij
  exact Prod.ext hij.1 (Fin.ext hij.2)

private def w228326 (w815056 : k ≤ m) : {α : w536022 κ m // (α.2 : ℕ) ≤ k} ≃ w536022 κ k where
  toFun a := v105279 a.1 a.2
  invFun β := ⟨up w815056 β, Nat.lt_succ_iff.mp β.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem w051669 (w815056 : k ≤ m) {R : w131897 → (w536022 κ m → ZMod q')} (hR : w369767 R) :
    w369767 fun o β => R o (up w815056 β) := by
  have h := w523873 hR ((Equiv.piEquivPiSubtypeProd (fun α : w536022 κ m => (α.2 : ℕ) ≤ k)
    fun _ => ZMod q').trans (Equiv.prodCongr (Equiv.arrowCongr (w228326 w815056) (Equiv.refl _)) (Equiv.refl _)))
  exact w812984 (E' := fun o (a : {α : w536022 κ m // ¬ (α.2 : ℕ) ≤ k}) => R o a.1) h

private def w251551 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem w544586 (n m : ℕ) [NeZero n] [NeZero m] : v527728 (w251551 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // w251551 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [w251551]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [w251551] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def w960688 (n m : ℕ) : ZMod n × ZMod m ≃ ZMod n × ZMod m where
  toFun p := (p.1 - ((p.2.val : ℕ) : ZMod n), p.2)
  invFun p := (p.1 + ((p.2.val : ℕ) : ZMod n), p.2)
  left_inv p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv p := Prod.ext (add_sub_cancel_right _ _) rfl

private theorem w286981 {Γ : Type} (Z : w131897 → Γ) (c : ℝ≥0) (z : w.A.M.F) : w831599 Z (c • z) = c • w831599 Z z := by
  have hp := w304560 (w140289 Z).1 (w140289 Z).2 z
  have hp1 : v050344 Z (w831599 Z z) := hp.1
  have hp2 : w530770 z (w831599 Z z) = w225675 (w831599 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, v050344 Z u → w530770 z u ≤ w530770 (w831599 Z z) u := fun u hu => hp.2.2.1 u hu
  refine w894829.w340780 (w140289 Z).1 (w140289 Z).2 ((w140289 Z).1.smul c _ hp1)
    (fun v w573381 => ?_) ?_
  · rw [w903466.w126598, w903466.w126598]
    exact mul_le_mul_of_nonneg_left (hp3 v w573381) (NNReal.coe_nonneg c)
  · rw [w903466.w889675, w903466.w335579, hp2]
    exact le_of_eq (by ring)

private theorem w839499 {Γ Δ : Type} {L : w131897 → Γ} {L' : w131897 → Δ} (w734074 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.v463997 = 0) (hxL : v050344 L x) (hy : v050344 L' y) (hy' : v050344 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : w521195 (0 : w.A.M.F) := w518011 (by rw [w560912.w745794])
  have w526108 : w521195 (x ⊞₂ 0) := by rw [w360789]; exact w518011 hx
  have h := (w986775 (W := w.A.tow058570) w734074 (w518011 hx) i0 w526108 hxL (w080701.v887503.w918122 L) hy hy').2.2
  simpa only [w305512, w360789] using h

private def w876993 (lam c' : ℝ≥0) (F : w536022 κ m → w889322 w (ZMod Q)) (G : w536022 κ k → w889322 w (ZMod q'))
    (α : w536022 κ m) : w889322 w (ZMod Q × ZMod q') :=
  if h : (α.2 : ℕ) ≤ k then
    v477383.add (v477383.v663963 (w251551 Q q') (w544586 Q q') (F α))
      (v477383.add (v477383.v663963 Prod.snd v477383.w650351 (w889322.w780036 lam))
        (v477383.v663963 Prod.snd v477383.w650351 (w889322.smul c' (G (v105279 α h)))))
  else v477383.v663963 Prod.fst v477383.w668252 (F α)

private theorem w476363 (w815056 : k ≤ m) (lam c' : ℝ≥0) {F H : w536022 κ m → w889322 w (ZMod Q)}
    {G : w536022 κ k → w889322 w (ZMod q')} {e : w536022 κ m → ℝ}
    (w800715 : ∀ (β : w536022 κ k) (Z : w131897 → ZMod Q) (X' : w131897 → ZMod q'), w369767 (fun o => (Z o, X' o)) →
      dist (w831599 Z (((F (up w815056 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • w851296 w.A.tow058570 X')) ((H (up w815056 β)).Y Z) ≤ e (up w815056 β))
    (w539582 : ∀ α : w536022 κ m, k < (α.2 : ℕ) → v477383.w623087 (F α) (H α) (e α)) (α : w536022 κ m) :
    v477383.w623087 (v477383.push (w876993 lam c' F G α)) (H α) (e α) := by
  intro Z w512847
  obtain ⟨X', hX', w418712⟩ := w264918 (ZMod q') w512847.1
  have w437781 : w369767 (v908891 Z X') := w250976.2 ⟨w512847, hX', w418712.symm⟩
  rw [v477383.w870069 _ Z X' w437781]
  by_cases h : (α.2 : ℕ) ≤ k
  · have hL : w369767 (v908891 (fun o => Z o - ((X' o).val : ZMod Q)) X') := w523873 w437781 (w960688 Q q')
    obtain ⟨w161208, -, w467514⟩ := w250976.1 hL
    have w107972 : (w876993 lam c' F G α).Y (v908891 Z X') =
        ((F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G (v105279 α h)).Y X') ⊞₂
          lam • w851296 w.A.tow058570 X' := by
      unfold w876993
      rw [dif_pos h]
      show (F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂
        (lam • w851296 w.A.tow058570 X' ⊞₂ c' • (G (v105279 α h)).Y X') = _
      rw [w661912 (lam • _) (c' • _)]
      exact (w839499 w467514 ((F α).mean _ w161208) ((F α).fix _ w161208)
        ((w889322.smul c' (G (v105279 α h))).fix X' hX') ((w889322.w780036 lam).fix X' hX')).symm
    rw [w107972]
    exact w800715 (v105279 α h) Z X' w437781
  · have w107972 : (w876993 lam c' F G α).Y (v908891 Z X') = (F α).Y Z := by
      unfold w876993
      rw [dif_neg h]
      rfl
    rw [w107972, w565168.w606451 ((F α).fix Z w512847)]
    exact w539582 α (by omega) Z w512847

private def w249299 (w815056 : k ≤ m) (F : w536022 κ m → w889322 w (ZMod Q)) (X : w131897 → w536022 κ m → ZMod Q)
    (R : w131897 → w536022 κ m → ZMod q') (α : w536022 κ m) : w.A.M.F :=
  if (α.2 : ℕ) ≤ k then (F α).Y (fun o => X o α - (((R o α).val : ℕ) : ZMod Q)) else (F α).Y fun o => X o α

private def w427908 (w815056 : k ≤ m) (lam c' : ℝ≥0) (G : w536022 κ k → w889322 w (ZMod q')) (R : w131897 → w536022 κ m → ZMod q')
    (β : w536022 κ k) : w.A.M.F :=
  lam • w851296 w.A.tow058570 (fun o => R o (up w815056 β)) ⊞₂ c' • (G β).Y fun o => R o (up w815056 β)

private def w172123 (w815056 : k ≤ m) (lam c' : ℝ≥0) (G : w536022 κ k → w889322 w (ZMod q')) (R : w131897 → w536022 κ m → ZMod q')
    (α : w536022 κ m) : w.A.M.F :=
  if h : (α.2 : ℕ) ≤ k then w427908 w815056 lam c' G R (v105279 α h) else 0

private theorem w154686 (w815056 : k ≤ m) (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    (F : w536022 κ m → w889322 w (ZMod Q)) (G : w536022 κ k → w889322 w (ZMod q'))
    (X : w131897 → w536022 κ m → ZMod Q) (R : w131897 → w536022 κ m → ZMod q') (hV : w369767 fun o α => (X o α, R o α))
    (hU : w369767 fun o β => R o (up w815056 β)) :
    (v477383.v663963 (w689578 (κ := κ) (m := m) (k := k) Q q') (v477383.w546029 _)
      (w917177 (w889322.smul c (w889322.v361912 F)) (v477383.add (w889322.w780036 a) (w889322.smul b (w889322.v361912 G))))).Y
        (v908891 X fun o β => R o (up w815056 β)) =
      c • (w889322.v361912 (w876993 lam c' F G)).Y fun o α => (X o α, R o α) := by
  obtain ⟨w406998, w021286⟩ := (w834876 (E := fun α o => (X o α, R o α))).1 hV
  obtain ⟨w079495, w969483⟩ := (w834876 (E := fun β o => R o (up w815056 β))).1 hU
  have hC := fun α : w536022 κ m => w471628 w.A (fun o => (X o α, R o α))
  have w286941 : ∀ α, w369767 fun o => R o α := fun α => w949131 (w406998 α)
  have w815779 : ∀ α, w369767 fun o => X o α := fun α => w812984 (w406998 α)
  have w246726 : ∀ α o, ((((w269484 (m := m) k fun β => (((R o (up w815056 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q) =
      if (α.2 : ℕ) ≤ k then (((R o α).val : ℕ) : ZMod Q) else 0 := by
    intro α o
    unfold w269484
    split_ifs with h
    · exact Int.cast_natCast _
    · exact Int.cast_zero
  have hf : (fun α => (F α).Y fun o => X o α -
      ((((w269484 (m := m) k fun β => (((R o (up w815056 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) = w249299 w815056 F X R := by
    funext α
    unfold w249299
    split_ifs with h
    · congr 1; funext o; rw [w246726, if_pos h]
    · congr 1; funext o; rw [w246726, if_neg h, sub_zero]
  have w835404 : ∀ α, w249299 w815056 F X R α ∈ w816920 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold w249299
    split_ifs with h
    · have hS : w369767 fun o => w251551 Q q' (X o α, R o α) :=
        v477383.w723595 (w544586 Q q') _ (w406998 α)
      exact ⟨v050344.mono ((F α).fix _ hS) (fun ω ω' h => congrArg (w251551 Q q') h), (F α).mean _ hS⟩
    · exact ⟨v050344.mono ((F α).fix _ (w815779 α)) (fun ω ω' h => congrArg Prod.fst h), (F α).mean _ (w815779 α)⟩
  have w209242 : ∀ α, w172123 w815056 lam c' G R α ∈ w816920 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold w172123
    split_ifs with h
    · have w707145 : w851296 w.A.tow058570 (fun o => R o α) ∈ w816920 w.A (fun o => (X o α, R o α)) :=
        ⟨v050344.mono (w866599 (w286941 α).1) (fun ω ω' h => congrArg Prod.snd h), v477383.w521421 _ (w286941 α).1⟩
      have hG : (G (v105279 α h)).Y (fun o => R o α) ∈ w816920 w.A (fun o => (X o α, R o α)) :=
        ⟨v050344.mono ((G _).fix _ (w286941 α)) (fun ω ω' h => congrArg Prod.snd h), (G _).mean _ (w286941 α)⟩
      exact (hC α).box _ ((hC α).smul lam _ w707145) _ ((hC α).smul c' _ hG)
    · exact ⟨v477383.w549490 _, v477383.w133885⟩
  have h1 : w381257 Finset.univ (w427908 w815056 lam c' G R) = w381257 Finset.univ (w172123 w815056 lam c' G R) := by
    obtain ⟨K, hK, hmem, -⟩ := w525773 w021286 (x := w172123 w815056 lam c' G R)
      fun α => ⟨w518011 (w209242 α).2, (w209242 α).1⟩
    have e1 := w870219 hK (w172123 w815056 lam c' G R) hmem (up w815056) Finset.univ
      fun i _ j _ hij => w581928 w815056 hij
    have e2 := w235427 hK (w172123 w815056 lam c' G R) hmem _ Finset.univ (Finset.univ.image (up w815056)) rfl
      (Finset.subset_univ _) fun α _ hα => by
        unfold w172123
        rw [dif_neg]
        intro h
        exact hα (Finset.mem_image.2 ⟨v105279 α h, Finset.mem_univ _, rfl⟩)
    rw [e2, ← e1]
    congr 1
    funext β
    unfold w172123
    rw [dif_pos (show ((up w815056 β).2 : ℕ) ≤ k from Nat.lt_succ_iff.mp β.2.isLt)]
    rfl
  have h2 : lam • w851296 w.A.tow058570 (fun o β => R o (up w815056 β)) ⊞₂
      c' • w381257 Finset.univ (fun β => (G β).Y fun o => R o (up w815056 β)) = w381257 Finset.univ (w427908 w815056 lam c' G R) := by
    have w963781 : w851296 w.A.tow058570 (fun o β => R o (up w815056 β)) =
        w381257 Finset.univ fun β => w851296 w.A.tow058570 fun o => R o (up w815056 β) :=
      (w950493 w.A w969483 fun β => (w079495 β).1).symm
    rw [w963781, w080701.w024786, w080701.w024786]
    exact (w734171 w.A w969483
      (fun β => (w471628 w.A _).smul lam _ ⟨w866599 (w079495 β).1, v477383.w521421 _ (w079495 β).1⟩)
      (fun β => (w471628 w.A _).smul c' _ ⟨(G β).fix _ (w079495 β), (G β).mean _ (w079495 β)⟩)).2
  have h3 := (w734171 w.A w021286 w835404 w209242).2
  have h4 : (fun α => w249299 w815056 F X R α ⊞₂ w172123 w815056 lam c' G R α) =
      fun α => (w876993 lam c' F G α).Y fun o => (X o α, R o α) := by
    funext α
    unfold w249299 w172123 w876993
    split_ifs with h
    · rfl
    · rw [w360789]; rfl
  show c • w381257 Finset.univ (fun α => (F α).Y fun o => X o α -
      ((((w269484 (m := m) k fun β => (((R o (up w815056 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) ⊞₂
      (a • w851296 w.A.tow058570 (fun o β => R o (up w815056 β)) ⊞₂
        b • w381257 Finset.univ (fun β => (G β).Y fun o => R o (up w815056 β))) = _
  rw [hf, ha, hb, mul_smul, mul_smul, ← w658576, ← w658576, h2, h1, h3, h4]
  rfl

end Helpers

theorem w644079 {w : w883580.w178017} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (w815056 : k ≤ m)
    (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    {F H : w536022 κ m → w889322 w (ZMod Q)} {G : w536022 κ k → w889322 w (ZMod q')} {e : w536022 κ m → ℝ} (he : ∀ α, 0 ≤ e α)
    (w800715 : ∀ (β : w536022 κ k) (Z : w131897 → ZMod Q) (X' : w131897 → ZMod q'), w369767 (fun o => (Z o, X' o)) →
      dist (w831599 Z (((F (up w815056 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • w851296 w.A.tow058570 X')) ((H (up w815056 β)).Y Z) ≤ e (up w815056 β))
    (w539582 : ∀ α : w536022 κ m, k < (α.2 : ℕ) → v477383.w623087 (F α) (H α) (e α)) :
    v477383.w623087 (w213313 (w889322.smul c (w889322.v361912 F)) (v477383.add (w889322.w780036 a) (w889322.smul b (w889322.v361912 G))))
      (w889322.smul c (w889322.v361912 H)) (c * √(∑ α, e α ^ 2)) := by
  have hN := v477383.w623087.smul c (v477383.w623087.v361912 fun α => w476363 (F := F) (H := H) (G := G) w815056 lam c' w800715 w539582 α)
  intro X hX
  obtain ⟨R, hR, w418712⟩ := w264918 (w536022 κ m → ZMod q') hX.1
  have hXR : w369767 (v908891 X R) := w250976.2 ⟨hX, hR, w418712.symm⟩
  have hV : w369767 fun o α => (X o α, R o α) := w523873 hXR v477383.w750526
  have hU := w051669 w815056 hR
  have w651203 : w369767 (v908891 X fun o β => R o (up w815056 β)) :=
    w250976.2 ⟨hX, hU, Indep.mono w418712.symm (fun _ _ h => h) fun ω ω' h => by simp only [h]⟩
  have w107972 : (w213313 (w889322.smul c (w889322.v361912 F)) (v477383.add (w889322.w780036 a) (w889322.smul b (w889322.v361912 G)))).Y X =
      ((w889322.v361912 fun α => v477383.push (w876993 lam c' F G α)).smul c).Y X := by
    show (v477383.push _).Y X = c • (w889322.v361912 fun α => v477383.push (w876993 lam c' F G α)).Y X
    rw [v477383.w870069 _ X _ w651203, w154686 w815056 c a b lam c' ha hb F G X R hV hU, w286981,
      ← v477383.w373455 (w876993 lam c' F G) X hX, v477383.w870069 _ X R hXR]
    rfl
  rw [w107972]
  exact hN X hX

end w920300.v193216.w058697.w398332
