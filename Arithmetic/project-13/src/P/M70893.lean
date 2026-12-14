module

public import P.M12605
import P.M12953

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w080701
variable {Γ Δ Θ : Type}

namespace w063112
theorem w420725 {J : Finset v642603} {E : w131897 → Γ} : (w036615.v114596 J).Is E ↔ Setoid.ker E = w253013 J := Iff.rfl

theorem w963161 {J : Finset v642603} {E : w131897 → Γ} (h : (w036615.v114596 J).Is E) : DependsOn E (J : Set v642603) :=
  w736670.2 (w420725.1 h).ge

theorem w692800 [Fintype Γ] {J : Finset v642603} {E : w131897 → Γ} (h : (w036615.v114596 J).Is E)
    (card : Fintype.card (w934409 J) = Fintype.card Γ) : w369767 E := by
  have inj : Function.Injective fun x => E (v973109 J x) := fun x y e => by
    have : w253013 J (v973109 J x) (v973109 J y) := (w420725.1 h).le e
    exact (w465715 J x).symm.trans (Eq.trans this (w465715 J y))
  have := w523873 (w824000 J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, w977548 (w963161 h)] using this

theorem w393041 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (w934409 {v558972 q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {v558972 q l} fun n => Fintype.card (Fin (w855532.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem w603041 (I : Finset v642603) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset v642603, Disjoint I J ∧ Fintype.card (w934409 J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{v558972 q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    w393041 hq l⟩
end w063112

theorem w945056 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset v642603) :
    ∃ (E : w131897 → Γ) (J : Finset v642603), Disjoint I J ∧ w369767 E ∧ (w036615.v114596 J).Is E := by
  obtain ⟨J, hd, card⟩ := w063112.w603041 I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (w886509 J ω), J, hd, w063112.w523873 (w824000 J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem w264918 (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : w131897 → Δ} (h : Loc Z) :
    ∃ E : w131897 → Γ, w369767 E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, w513829⟩ := w945056 Γ I
  ⟨E, hE, w188743 (w063112.w963161 w513829) hI hd.symm⟩

namespace w063112
theorem w152710 {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    w932335.v780494 (fun x : {x // p x} => q x) * w932335.v780494 p = w932335.v780494 fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold w932335.v780494
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem w642039 {Z' : w131897 → Δ} {E : w131897 → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset v642603) :
    ∃ (φ : Set.range E → w131897 → Δ) (J : Finset v642603), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set v642603)) ∧
      ∀ e z, v780494 (fun ω => φ e ω = z) * v780494 (fun ω => E ω = e) = v780494 fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := w334028 h' hE
  have := hE.v328050.fintype
  let fib : Set.range E → Type := fun e => {x : w934409 K // E (v973109 K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨w886509 K ω, (w977548 hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, w513829⟩ := w945056 (∀ e, fib e) I
  refine ⟨fun e ω => Z' (v973109 K (T ω e).1), J, hd,
    fun e => w366782 (w963161 w513829) (w733382 T fun t => Z' (v973109 K (t e).1)), fun e z => ?_⟩
  rw [w134808 ((w834876 (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (v973109 K x.1) = z,
    w432888 (w366782 hK (w733382 E (· = e.1))),
    w432888 (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact w152710 (fun x => E (v973109 K x) = e) fun x => Z' (v973109 K x) = z
end w063112

theorem w917932.w855205 {Z : w131897 → Γ} {Z' : w131897 → Δ} {E : w131897 → Θ} (h : w917932 Z Z' E) (hE : w704569 E Z)
    {I : Finset v642603} (hI : DependsOn Z (I : Set v642603)) : ∃ (g : w328301) (I₁ : Finset v642603), Disjoint I I₁ ∧
      w205776 g Z = Z ∧ w704569 (w205776 g Z') (v908891 E (w886509 I₁)) := by
  obtain ⟨w512847, hZ', w076789, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := w063112.w642039 hZ' w076789 I
  let Y : w131897 → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : w704569 Y (v908891 E (w886509 J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (w359708.w947243.1 (congrArg Prod.snd e))
  have w118672 : w294322 (v908891 Z Z') (v908891 Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ w644953, Z w644953 = c
    swap
    · rw [w063112.w030168 fun ω hω => hc ⟨ω, hω.1⟩, w063112.w030168 fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨w644953, rfl⟩ := hc
    have e₁ : v780494 (fun ω => Z ω = Z w644953 ∧ Z' ω = z) = v780494 fun ω => Z ω = Z w644953 ∧ Z' ω = z ∧ E ω = E w644953 :=
      w063112.w262259 fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : v780494 (fun ω => Z ω = Z w644953 ∧ E ω = E w644953) = v780494 fun ω => Z ω = Z w644953 :=
      w063112.w262259 fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : v780494 (fun ω => Z ω = Z w644953 ∧ Y ω = z) = v780494 fun ω => Z ω = Z w644953 ∧ φ ⟨E w644953, w644953, rfl⟩ ω = z :=
      w063112.w262259 fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E w644953, w644953, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (w063112.w712618 (A := fun ω => E ω = E w644953) (w076789.comp (· = E w644953)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (w188743 hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := w063112.w058781 (w512847.v908891 hZ') (w512847.v908891 ((w076789.v908891 (w063112.w977788 J)).w966344 hY)) w118672
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace w063112
theorem w745077 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) (g : w328301) : (B.move g).Is (w205776 g Z) :=
  congrArg (v973332.move g.1) h
theorem w351608 {B : w036615} {Z : w131897 → Γ} (h : B.w901580 Z) (g : w328301) : (B.move g).w901580 (w205776 g Z) :=
  w359708.w312022 g.1 h
theorem w968837 {B : w036615} {Z : w131897 → Γ} (h : B.w490609 Z) (g : w328301) : (B.move g).w490609 (w205776 g Z) :=
  ⟨h.1.w205776 g, w359708.w312022 g.1 h.2⟩
theorem w965917 (B : w036615) : B.move B.g⁻¹ = w036615.v114596 B.I := by
  rw [w036615.move, inv_mul_cancel, w036615.v114596]

theorem w316895 {I J : Finset v642603} (hd : Disjoint I J) {Z : w131897 → Γ} (h : DependsOn Z (J : Set v642603)) :
    (w036615.v114596 I).w490609 Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => w359708.w741378.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem w499119 {I J : Finset v642603} (hd : Disjoint I J) : v187697 I = w253013 J ⊓ v187697 (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (w359708.w244883 Finset.subset_union_left)) ?_
  · exact fun _ _ e => w359708.w947243.2 fun n hn => w359708.w741378.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using w359708.w852322 (I := I) (I' := I ∪ J)

theorem w036228 [Fintype Γ] {I J : Finset v642603} (hd : Disjoint I J) {X Y : w131897 → Γ}
    (hX : (w036615.v114596 I).Is X) (hY : (w036615.v114596 J).Is Y) (w275999 : w369767 X) (w292639 : w369767 Y) :
    ∃ g : w328301, w205776 g Y = X ∧ (v187697 J).move g.1 = v187697 I := by
  have dX := w963161 hX
  have w492105 := w963161 hY
  have ind := w188743 dX w492105 hd
  obtain ⟨g, w876644, hg⟩ := conj (Finset.union_comm J I ▸ w020749 w492105 dX) (w020749 dX w492105)
    (w083852 ind.symm ind (w664926 w292639 w275999) (w664926 w275999 w292639))
  have hXY : w205776 g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [w499119 hd.symm, v973332.w005936, Finset.union_comm J I, w876644.w901088.2, ← w420725.1 hX, ← w651897, hXY,
    w420725.1 hY, ← w499119 hd]

theorem w078015 [Fintype Γ] {B B' : w036615} {X Y : w131897 → Γ} (hX : B.Is X) (hY : B'.Is Y) (w275999 : w369767 X)
    (w292639 : w369767 Y) : ∃ g : w328301, w205776 g Y = X ∧ (B'.move g).w511153 = B.w511153 := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, w087680, hE⟩ := w945056 Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := w036228 hd.1 (w965917 B ▸ w745077 hX B.g⁻¹) hE (w275999.w205776 _) w087680
  obtain ⟨k, hk, w292559⟩ := w036228 hd.2.symm hE (w965917 B' ▸ w745077 hY B'.g⁻¹) w087680 (w292639.w205776 _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [w514767, w514767, w514767, hk, hg, w099624]
  · change v973332.move B.g.1 (v973332.move g.1 (v973332.move k.1 (B'.move B'.g⁻¹).w511153)) = _
    rw [w965917]
    exact congrArg (v973332.move B.g.1) ((congrArg (v973332.move g.1) w292559).trans cg)

theorem w318515 (I J : Finset v642603) : w253013 (I ∪ J) = w253013 I ⊓ w253013 J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, w359708.w947243, Finset.forall_mem_union]
end w063112

theorem Indep.w503276 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : ∃ B : w036615, B.w901580 Z ∧ B.w490609 Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, w513829⟩ := w063112.w413485 h.2.1 I
  have ind := w188743 hI w513829 hd
  obtain ⟨g, hg, hg'⟩ := w063112.w058781 (ind.1.v908891 ind.2.1) (h.1.v908891 h.2.1)
    (w063112.w083852 ind h (fun _ => rfl) (w063112.w846984 h.2.1 k))
  have on : (w036615.v114596 I).w901580 Z := w736670.1 hI
  exact ⟨(w036615.v114596 I).move g, hg ▸ w063112.w351608 on g, hg' ▸ w063112.w968837 (w063112.w316895 hd w513829) g⟩

theorem w369767.w503276 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) :
    ∃ B : w036615, B.Is E ∧ B.w490609 Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, w513829⟩ := w945056 Γ I
  have ind := w188743 (w063112.w963161 w513829) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := w063112.w058781 (ind.1.v908891 ind.2.1) (h.1.v908891 h.2.1)
    (w063112.w083852 ind h (w063112.w664926 u₀ hE) fun _ => rfl)
  exact ⟨(w036615.v114596 J).move g, hg ▸ w063112.w745077 w513829 g, hg' ▸ w063112.w968837 (w063112.w316895 hd.symm hI) g⟩

theorem w036615.w528022 [Fintype Γ] [Fintype Δ] {B : w036615} {E : w131897 → Γ} {E' : w131897 → Δ} (h : B.Is (v908891 E E'))
    (hu : w369767 (v908891 E E')) : ∃ B₁ B₂, B.v265048 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, w292639, hY⟩ := w945056 Γ ∅
  obtain ⟨Y', J', hd, w151913, hY'⟩ := w945056 Δ J
  have w373605 : (w036615.v114596 (J ∪ J')).Is (v908891 Y Y') := by
    rw [w063112.w420725, w063112.w318515, ← w063112.w420725.1 hY, ← w063112.w420725.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, w511153⟩ := w063112.w078015 h w373605 hu
    (w250976.2 ⟨w292639, w151913, w188743 (w063112.w963161 hY) (w063112.w963161 hY') hd⟩)
  have e : w205776 g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : w205776 g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ w063112.w745077 w373605 g), w511153.symm⟩,
    e ▸ w063112.w745077 hY g, e' ▸ w063112.w745077 hY' g⟩

theorem w036615.Is.v807956 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) : Loc Z :=
  ((w063112.w977788 B.I).w205776 B.g).w966344 fun _ _ e => Eq.ge h e

theorem w583069 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (w036615.v114596 {v558972 q l}).Is (v724479 q l) := by
  have lt : ∀ ω : w131897, (ω (v558972 q l) : ℕ) < q := fun ω => (ω (v558972 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine w063112.w420725.2 (Setoid.ext fun ω ω' => ?_)
  rw [w359708.w947243, Setoid.ker_def, v724479, v724479, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem w750216 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    w369767 fun ω α => v724479 q (i α) ω :=
  w834876.2 ⟨fun _ => w063112.w692800 (w583069 hq _) ((w063112.w393041 hq _).trans (ZMod.card q).symm),
    w063112.w902886 (fun α => w063112.w963161 (w583069 hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem w036615.w117881 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : w036615}
    {E : σ → w131897 → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : w369767 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : w328301, (∀ α, w205776 g (v724479 q (i α)) = E α) ∧
      (w036615.mk g (Finset.univ.image fun α => v558972 q (i α))).w511153 = B.w511153 := by
  have names : (w036615.v114596 (Finset.univ.image fun α => v558972 q (i α))).Is fun ω α => v724479 q (i α) ω := by
    refine w063112.w420725.2 (Setoid.ext fun ω ω' => ?_)
    rw [w359708.w947243, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (w063112.w420725.1 (w583069 hq (i α))) ω ω'
    rw [w359708.w947243] at this
    simpa using this
  obtain ⟨g, hg, w511153⟩ := w063112.w078015 hB names hE (w750216 hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, w511153⟩

end w357961.w080701
