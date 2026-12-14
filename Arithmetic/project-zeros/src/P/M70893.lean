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

theorem w420725 {J : Finset v642603} {E : w131897 → Γ} :
    (w036615.v114596 J).Is E ↔ Setoid.ker E = w253013 J := Iff.rfl

theorem w963161 {J : Finset v642603} {E : w131897 → Γ} (h : (w036615.v114596 J).Is E) : DependsOn E
    (J : Set v642603) := by
  intro x y hxy
  have w441061 : (w253013 J) x y := funext fun n : J => hxy n n.2
  rwa [← w420725.mp h] at w441061

theorem w692800 [Fintype Γ] {J : Finset v642603} {E : w131897 → Γ} (h : (w036615.v114596 J).Is E)
    (card : Fintype.card (w934409 J) = Fintype.card Γ) : w369767 E := by
  let f : w934409 J → Γ := fun x => E (v973109 J x)
  have hf : Function.Injective f := fun x y hxy => by
    have w806241 : w886509 J (v973109 J x) = w886509 J (v973109 J y) := (w420725.mp h ▸ hxy : w253013 J _ _)
    rwa [w465715, w465715] at w806241
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have w214820 : E = fun ω => e (w886509 J ω) := funext fun ω => (w977548 (w963161 h) ω).symm
  exact w214820 ▸ w523873 (w824000 J) e

theorem w393041 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (w934409 {v558972 q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem w603041 (I : Finset v642603) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset v642603, Disjoint I J ∧ Fintype.card (w934409 J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{v558972 q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      w393041 h _⟩

end w063112

theorem w945056 (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset v642603) :
    ∃ (E : w131897 → Γ) (J : Finset v642603), Disjoint I J ∧ w369767 E ∧ (w036615.v114596 J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := w063112.w603041 I (Fintype.card_pos (α := Γ))
  let e : w063112.w934409 J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (w036615.v114596 J).Is fun ω => e (w886509 J ω) :=
    w063112.w420725.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, w063112.w692800 his hcard, his⟩

theorem w264918 (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : w131897 → Δ} (h : Loc Z) :
    ∃ E : w131897 → Γ, w369767 E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := w945056 Γ I
  exact ⟨E, hunif, w188743 (w063112.w963161 his) hI hIJ.symm⟩

namespace w063112

theorem w152710 {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    w932335.v780494 (fun x : {x // p x} => q x) * w932335.v780494 p = w932335.v780494 fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold w932335.v780494
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem w387598 {Z : w131897 → Δ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (P : Δ → Prop) :
    v780494 (fun ω => P (Z ω)) = w932335.v780494 fun x : w934409 I => P (Z (v973109 I x)) := by
  rw [w432888 fun ω ω' hh => congrArg P (h hh)]; unfold w631387; congr 1

private theorem w510791 {p : v642603 → Prop} {ω ω' : w131897} :
    Setoid.ker (fun (ω : w131897) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem w642039 {Z' : w131897 → Δ} {E : w131897 → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset v642603) :
    ∃ (φ : Set.range E → w131897 → Δ) (J : Finset v642603), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set v642603)) ∧
      ∀ e z, v780494 (fun ω => φ e ω = z) * v780494 (fun ω => E ω = e) = v780494 fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.v328050 hE).fintype
  obtain ⟨K, hK⟩ := Loc.v908891 h' hE
  have w152082 : DependsOn E (K : Set v642603) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : w934409 K // E (v973109 K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨w886509 K ω, (w977548 w152082 ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, w697923⟩ := w945056
    ((e : Set.range E) → {x : w934409 K // E (v973109 K x) = e}) I
  refine ⟨fun e ω => Z' (v973109 K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (v973109 K (t e).1)) (w963161 w697923 h), fun e z => ?_⟩
  rw [w134808 (((w834876 (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (v973109 K x.1) = z),
    w387598 w152082 (· = e.1), w387598 (Z := v908891 Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert w152710 (fun x => E (v973109 K x) = e.1) (fun x => Z' (v973109 K x) = z) using 2

end w063112

theorem w917932.w855205 {Z : w131897 → Γ} {Z' : w131897 → Δ} {E : w131897 → Θ} (h : w917932 Z Z' E)
    (hE : w704569 E Z)
    {I : Finset v642603} (hI : DependsOn Z (I : Set v642603)) : ∃ (g : w328301) (I₁ : Finset v642603),
        Disjoint I I₁ ∧
      w205776 g Z = Z ∧ w704569 (w205776 g Z') (v908891 E (w886509 I₁)) := by
  obtain ⟨w512847, hZ', w745764, w500537⟩ := h
  obtain ⟨φ, J, hIJ, w176813, hφ⟩ := w063112.w642039 hZ' w745764 I
  let Y : w131897 → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : w704569 Y (v908891 E (w886509 J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (w176813 _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices w451795 : w294322 (v908891 Z Z') (v908891 Z Y) by
    obtain ⟨g, hg, hg'⟩ := w063112.w058781 (Loc.v908891 w512847 hZ')
      (Loc.v908891 w512847 (Loc.w966344 (Loc.v908891 w745764 (w063112.w977788 J)) hY)) w451795
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨w644953, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [w063112.w030168 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      w063112.w030168 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E w644953, w644953, rfl⟩
  have w356727 : ∀ ω, Z ω = Z w644953 → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω w644953 h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (v780494 fun ω => v908891 Z Z' ω = (Z w644953, z)) =
      v780494 fun ω => Z ω = Z w644953 ∧ Z' ω = z ∧ E ω = E w644953 := w063112.w262259 fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω w644953 (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (v780494 fun ω => v908891 Z Y ω = (Z w644953, z)) =
      (v780494 fun ω => Z ω = Z w644953) * v780494 fun ω => φ e ω = z := by
    rw [← w063112.w473642 (A := fun ω => Z ω = Z w644953)
      (fun ω ω' h => congrArg (· = Z w644953) (hI h)) (fun ω ω' h => congrArg (· = z) (w176813 _ h)) hIJ]
    exact w063112.w262259 fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (w356727 ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((w356727 ω h.1).trans h.2)⟩
  have w459613 : (v780494 fun ω => Z ω = Z w644953) = v780494 fun ω => Z ω = Z w644953 ∧ E ω = E w644953 :=
    w063112.w262259 fun ω => ⟨fun h => ⟨h, hE ω w644953 h⟩, And.left⟩
  rw [hleft, hright, w459613]
  refine mul_right_cancel₀ (?_ : 0 < v780494 fun ω => E ω = E w644953).ne' ?_
  · exact w063112.w712618 (Loc.comp w745764 (· = E w644953)) rfl
  rw [w500537, ← hφ e z, mul_assoc]

namespace w063112

theorem w745077 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) (g : w328301) : (B.move g).Is (w205776 g Z) :=
  (w651897 g Z).trans (congrArg _ h)

theorem w351608 {B : w036615} {Z : w131897 → Γ} (h : B.w901580 Z) (g : w328301) : (B.move g).w901580 (w205776 g Z) :=
  ((v973332.w529775 g.1).2 h).trans_eq (w651897 g Z).symm

theorem w968837 {B : w036615} {Z : w131897 → Γ} (h : B.w490609 Z) (g : w328301) :
    (B.move g).w490609 (w205776 g Z) :=
  ⟨Loc.w205776 h.1 g, ((v973332.w529775 g.1).2 h.2).trans_eq (w651897 g Z).symm⟩

theorem w965917 (B : w036615) : B.move B.g⁻¹ = w036615.v114596 B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : w036615)) (inv_mul_cancel B.g)

theorem w316895 {I J : Finset v642603} (hd : Disjoint I J) {Z : w131897 → Γ}
    (h : DependsOn Z (J : Set v642603)) :
    (w036615.v114596 I).w490609 Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    w510791.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem w499119 {I J : Finset v642603} (hd : Disjoint I J) : v187697 I = w253013 J ⊓ v187697 (I ∪ J) := by
  ext ω ω'
  unfold v187697 w253013
  rw [Setoid.inf_iff_and, w510791, w510791, w510791]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨w513829, hIJ'⟩ n hn => ?_⟩
  exact if w273250 : n ∈ J then w513829 n w273250 else hIJ' n (Finset.notMem_union.2 ⟨hn, w273250⟩)

private theorem w244529 {Γ : Type} (Z : w131897 → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (w855532.two_le n)⟩⟩

private theorem w299417 {g : Equiv.Perm w131897} {K : Finset v642603} (hg : Renaming g K) :
    v973332.move g (v187697 K) = v187697 K := by
  have e ω : v187697 K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((v187697 K).symm' (e ω')),
    fun h => ((v187697 K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem w995966 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) : (w036615.v114596 B.I).Is
    (w205776 B.g⁻¹ Z) := by
  simpa [w965917] using w745077 h B.g⁻¹

theorem w036228 [Fintype Γ] {I J : Finset v642603} (hd : Disjoint I J) {X Y : w131897 → Γ}
    (hX : (w036615.v114596 I).Is X) (hY : (w036615.v114596 J).Is Y) (w275999 : w369767 X) (w292639 : w369767 Y) :
    ∃ g : w328301, w205776 g Y = X ∧ (v187697 J).move g.1 = v187697 I := by
  obtain ⟨dX, w492105⟩ := And.intro (w963161 hX) (w963161 hY)
  obtain ⟨g, hg, e⟩ := conj (w020749 w492105 dX)
    ((w020749 dX w492105).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (w083852 (w188743 w492105 dX hd.symm) (w188743 dX w492105 hd)
      (w664926 w292639 w275999) (w664926 w275999 w292639))
  have w417174 : w205776 g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [w499119 hd.symm, show ∀ A B : v973332 v642603, v973332.move (↑g) (A ⊓ B) =
    v973332.move ↑g A ⊓ v973332.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← w420725.1 hX, ← w651897, w417174, w420725.1 hY, w299417 hg, Finset.union_comm J I,
    ← w499119 hd]

theorem w078015 [Fintype Γ] {B B' : w036615} {X Y : w131897 → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (w275999 : w369767 X)
    (w292639 : w369767 Y) : ∃ g : w328301, w205776 g Y = X ∧ (B'.move g).w511153 = B.w511153 := by
  have := w063112.w244529 X
  obtain ⟨E, K, hK, w087680, hE⟩ := w945056 Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := w036228 (Finset.disjoint_union_left.1 hK).2.symm
    hE (w995966 hY) w087680 (w369767.w205776 w292639 B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := w036228 (Finset.disjoint_union_left.1 hK).1
    (w995966 hX) hE (w369767.w205776 w275999 B.g⁻¹) w087680
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [w514767, e₁, e₂, w099624]
  · change v973332.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (v187697 B'.I) = v973332.move (↑B.g) (v187697 B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem w318515 (I J : Finset v642603) : w253013 (I ∪ J) = w253013 I ⊓ w253013 J := by
  ext ω ω'
  unfold w253013
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end w063112

theorem Indep.w503276 {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (h : Indep Z Z') : ∃ B : w036615, B.w901580 Z ∧ B.w490609 Z' := by
  obtain ⟨w512847, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := w063112.w413485 w512847 ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := w063112.w413485 hZ' I₁
  have hi := w188743 h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := w063112.w058781 (Loc.v908891 hi.1 hi.2.1) (Loc.v908891 w512847 hZ')
    (w063112.w083852 hi h (w063112.w846984 w512847 g₁)
      (w063112.w846984 hZ' g₂))
  have w408410 : (w036615.v114596 I₁).w901580 (w080701.w205776 g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨w036615.move g (w036615.v114596 I₁), e₁ ▸ w063112.w351608 w408410 g,
    e₂ ▸ w063112.w968837 (w063112.w316895 hI h₂) g⟩

theorem w369767.w503276 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) :
    ∃ B : w036615, B.Is E ∧ B.w490609 Z := by
  obtain ⟨w065503, ⟨I, hI⟩, -⟩ := id h
  have := w063112.w244529 E
  obtain ⟨E₀, J, hIJ, w636585, w513829⟩ := w945056 Γ I
  have w903079 := w063112.w963161 w513829
  obtain ⟨g, e₁, e₂⟩ := w063112.w058781 (Loc.v908891 ⟨J, w903079⟩ ⟨I, hI⟩) (Loc.v908891 w065503 ⟨I, hI⟩)
    (w063112.w083852 (w188743 w903079 hI hIJ.symm) h
      (w063112.w664926 w636585 hE) fun _ => rfl)
  exact ⟨w036615.move g (w036615.v114596 J), e₁ ▸ w063112.w745077 w513829 g,
    e₂ ▸ w063112.w968837 (w063112.w316895 hIJ.symm hI) g⟩

theorem w036615.w528022 [Fintype Γ] [Fintype Δ] {B : w036615} {E : w131897 → Γ} {E' : w131897 → Δ}
    (h : B.Is (v908891 E E'))
    (hu : w369767 (v908891 E E')) : ∃ B₁ B₂, B.v265048 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨w063112.w244529 E, w063112.w244529 E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := w945056 Γ ∅
  obtain ⟨E₂, J₂, w513829, w188269, h₂⟩ := w945056 Δ J₁
  have h₁₂ : (w036615.v114596 (J₁ ∪ J₂)).Is (v908891 E₁ E₂) := by
    rw [w063112.w420725, w063112.w318515,
      ← w063112.w420725.1 h₁, ← w063112.w420725.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := w250976.2 ⟨u₁, w188269, w188743
    (w063112.w963161 h₁) (w063112.w963161 h₂) w513829⟩
  obtain ⟨g, e, c⟩ := w063112.w078015 h h₁₂ hu u₁₂
  have e₁ : w205776 g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : w205776 g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, w513829, rfl, rfl, rfl, rfl,
    h ▸ e ▸ w063112.w745077 h₁₂ g, c.symm⟩,
    e₁ ▸ w063112.w745077 h₁ g, e₂ ▸ w063112.w745077 h₂ g⟩

theorem w036615.Is.v807956 {B : w036615} {Z : w131897 → Γ} (h : B.Is Z) : Loc Z := by
  rw [← w063112.w099624 B.g Z]
  exact Loc.w205776 ⟨B.I, w063112.w963161 (w063112.w995966 h)⟩ B.g

private theorem w613107 {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : w855532.size (v558972 q k) = q :=
  show q - 2 + 2 = q by omega

theorem w583069 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (w036615.v114596 {v558972 q l}).Is (v724479 q l) := by
  refine w063112.w420725.2 (Setoid.ext fun ω ω' => ?_)
  unfold w253013
  simp [v724479, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (w613107 hq _)), Fin.val_inj]

private theorem w326767 {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (w036615.v114596 (Finset.univ.image fun α => v558972 q (i α))).Is fun ω α => v724479 q (i α) ω := by
  refine w063112.w420725.2 (Setoid.ext fun ω ω' => ?_)
  unfold w253013
  simp [v724479, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (w613107 hq _)), Fin.val_inj]

theorem w750216 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    w369767 fun ω α => v724479 q (i α) ω := by
  refine w063112.w692800 (w326767 hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ w855532.size,
    Finset.prod_image (g := fun α => v558972 q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [w613107 hq]

theorem w036615.w117881 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : w036615}
    {E : σ → w131897 → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : w369767 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : w328301, (∀ α, w205776 g (v724479 q (i α)) = E α) ∧
      (w036615.mk g (Finset.univ.image fun α => v558972 q (i α))).w511153 = B.w511153 := by
  obtain ⟨g, hg, hcov⟩ := w063112.w078015 hB (w326767 hq i) hE
      (w750216 hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [w036615.move, w036615.v114596] using hcov⟩

end w357961.w080701
