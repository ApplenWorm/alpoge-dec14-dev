module

public import P.M92575
import P.M83263

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
def Over (𝒩 : Set (w943200 p m)) (x : Ω.F) : Prop :=
  ∀ (M : w322504.{0} (w702044 p)) (Φ : Ω.tov747052.Hom M.tov747052) (h : w322504.w289513 Φ) (n : w816164 M),
    (∀ N ∈ 𝒩, n.w746031 (w169362 h (X.ζ N))) → n.w746031 (w169362 h x)
def w791260 (𝒩 : Set (w943200 p m)) (φ : v879065 Ω) : Prop :=
  ∀ (M : w322504.{0} (w702044 p)) (Φ : Ω.tov747052.Hom M.tov747052) (h : w322504.w289513 Φ) (n : w816164 M),
    (∀ N ∈ 𝒩, n.w746031 (w169362 h (X.ζ N))) → n.w697109 (w520144 Φ φ)
variable {X} {𝒩 w640302 : Set (w943200 p m)} {x y : Ω.F} {φ ψ : v879065 Ω} {c : ℝ}
theorem Over.zeta {N : w943200 p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [w169362, w322504.w127528]
  exact n.w224517.w867545 (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.v665726 : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [w169362, w322504.w608777, ← w903466.v720974 n.up]
  exact n.w224517.w426290 n.w224517.w472739 0
theorem Over.v791575 {u : (v879065 Ω)ˣ} (hu : X.w791260 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (w287216 u • x) :=
  fun M Φ l n hn => by
    rw [w166058]
    exact w816164.w697109.w990904 (hu M Φ l n hn) (h M Φ l n hn)
theorem w791260.v122109 : X.w791260 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem w791260.mul (h : X.w791260 𝒩 φ) (h' : X.w791260 𝒩 ψ) : X.w791260 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem w791260.v308409 {u : (v879065 Ω)ˣ} (h : X.w791260 𝒩 u.1) : X.w791260 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => w816164.w697109.v308409 (u := Units.map (w520144 Φ).toMonoidHom u) (h M Φ l n hn)
theorem w791260.v688623 {N : w816164 Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.w807418) (f : ℝ → w702044 p) : X.w791260 𝒩 (N.v688623 f) :=
  fun M Φ l n hn => by
    rw [N.w196339 l]
    exact w816164.w961386 (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem w318313 (k k' : ℕ →₀ ℤ) : (X.v945348 (k + k')).up = (X.v945348 k).up ⊞₂ (X.v945348 k').up := by
  have add : v957874 (k + k') = v957874 k + v957874 k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.w499190 ?_) (X.C.w246466 _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem w701090 : (X.v945348 0).up = 0 := by
  refine .trans (congrArg X.C.w499190 ?_) X.C.w020489
  have zero : v957874 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem w687018 (k : ℕ →₀ ℤ) : (X.v945348 (-k)).up = (X.v945348 k).w807418 := by rw [w439379]; rfl
private def w520333 (X : w248723 m Ω κ) (𝒩 : Set (w943200 p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.v945348 k).up ∧ X.Over 𝒩 (X.v945348 (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, w701090]; exact ⟨.v665726, .v665726⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, w318313, w318313]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem w616478 {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → v657442 (v663444 l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.v945348 k).up ∧ X.Over 𝒩 (X.v945348 k).w807418 := by
  rw [← w687018]
  change k ∈ w520333 X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (w520333 X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.w778701 l ▸ Over.zeta line
  · rw [w687018]
    exact X.w198644 l ▸ Over.zeta off

private theorem w263898 (X : w248723 m Ω κ) (g : w234091 p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : w322504.{0} (w702044 p)) (Φ : Ω.tov747052.Hom M.tov747052) (h : w322504.w289513 Φ) (n : w816164 M),
      (∀ N ∈ {N | w858603 g l N}, n.w746031 (w169362 h (X.ζ N))) ∧
      ∀ {N : w943200 p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | w858603 g l N} x → n.w746031 (w169362 h (x ⊞₂ X.ζ N)) ∧
        w169362 h (x ⊞₂ X.ζ (N ⊔ v642264 (w080701.v099498 g l) j)) = w169362 h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, w224517, w990904⟩ := X.w517237 g l j hj
  let n : w816164 M := ⟨w169362 h (X.ζ (v642264 (w080701.v099498 g l) j)), o, w224517⟩
  have off : ∀ N ∈ {N | w858603 g l N}, n.w746031 (w169362 h (X.ζ N)) := fun N hN => w990904 N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.w470989 (.inl hN) (.inl (w616680 _ _)) (w354077.w170315 hN' j)]
  simp only [w169362, w322504.w127528]
  exact (n.w224517.w184614 (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section w392597
variable {g : w234091 p m} {l j : ℕ} (hj : j ≤ m + 1) {N : w943200 p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | w858603 g l N} x) (hy : X.Over {N | w858603 g l N} y)
include hj hN hN' hx hy
theorem w172310 (h : w623087 (x ⊞₂ X.ζ (N ⊔ v642264 (w080701.v099498 g l) j)) (y ⊞₂ X.ζ (N ⊔ v642264 (w080701.v099498 g l) j)) c) :
    w623087 (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, w553964, n, -, add⟩ := w263898 X g l hj
  rw [← w088271 w553964, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (w088271 w553964).1 (h.v193183 n.w224517 (add hN hN' hx).1 (add hN hN' hy).1)
theorem w468492 (hφ : X.w791260 {N | w858603 g l N} φ)
    (h : w633124 φ (x ⊞₂ X.ζ (N ⊔ v642264 (w080701.v099498 g l) j)) (y ⊞₂ X.ζ (N ⊔ v642264 (w080701.v099498 g l) j)) c) :
    w633124 φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, w553964, n, off, add⟩ := w263898 X g l hj
  rw [← w232054 w553964, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (w232054 w553964).1
    (h.v193183 n.w224517 (add hN hN' hx).1 (add hN hN' hy).1 (w816164.w233240.1 (hφ M Φ w553964 n off)).2)
end w392597
theorem w015213 (g : w234091 p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | w858603 g l N} x) (hy : ∀ l ∈ s, X.Over {N | w858603 g l N} y)
    (h : w623087 (x ⊞₂ X.ζ (⨆ l ∈ s, v642264 (w080701.v099498 g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, v642264 (w080701.v099498 g l) (j l))) c) :
    w623087 x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.w727006.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (w172310 (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => w616680 _ _
    · exact iSup₂_le fun a ha => (w354077.w803625 _ _).trans (w354077.w113902 g fun e => hl (e ▸ ha))

variable (X) in
def w631435 (k : ℕ →₀ ℤ) (B : w943200 p m) : Prop := w509634 (X.v945348 k) p fun _ (_ : Unit) => X.ζ B
namespace w631435
variable {k k' : ℕ →₀ ℤ} {B B' : w943200 p m}
theorem w043923 (h : w480725 B) (e : w735106 k B) : X.w631435 k B := w509634.w574338 fun _ _ => X.w834862 h e
theorem add (h : X.w631435 k B) (h' : X.w631435 k' B) : X.w631435 (k + k') B := w278568 h h'
theorem v464556 (e : ℕ) (h : X.w631435 ((p ^ e : ℤ) • k) B) : X.w631435 k B := w089411 e h
theorem map {g : w234091 p m} (hg : w161170 g k k') (hB : w480725 B) (h : X.w631435 k B) : X.w631435 k' (v481252 g B) := by
  have w043798 := X.w046511 (g := g) h
  simp only [X.w684678 hg, X.w217645 g hB] at w043798
  exact w043798
theorem v479243 (hB : w480725 B) (hB' : w480725 B') (d : Disjoint B B') (h : X.w631435 k B) (h' : X.w631435 k B') :
    X.w631435 k (B ⊔ B') := by
  rw [w631435, X.w470989 hB hB' d]
  exact w509634.box h h'
private theorem swap {A : w943200 p m} (n : w816164 Ω) (hn : n.up = X.ζ A) (hA : w480725 A) (hB : w480725 B) (hB' : w480725 B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (w990904 : n.w746031 (X.ζ B')) (up : (X.v945348 k).w746031 n.up)
    (w067924 : n.w746031 (X.v945348 k).up ∧ n.w746031 (X.v945348 k).w807418) (h : X.w631435 k B) : X.w631435 k B' := by
  obtain ⟨c, hc⟩ := w509634.box h (w509634.w574338 fun _ _ => up)
  have w222759 : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.w727006.mod _ _ hB hA, X.w727006.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => w816164.v286093.v193183 w990904 w067924.1 w067924.2 (w222759 ▸ hD i)⟩
private theorem w216266 {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ v657442 (v663444 a)) (h : X.w631435 k (B ⊔ B')) :
    X.w631435 (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := w354077.w874673 line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (w043923 (.inl (hB.sup (w616680 _ _))) (w354077.w272689 off line (-k a)))
  rw [← erase] at hc
  have w119464 := w616478 (X := X) (𝒩 := {N | w858603 1 a N}) (k := k.erase a) fun l hl =>
    w354077.w411773 fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf w443008 => ?_⟩
  have w918237 := w468492 (g := 1) hj hB off .v665726 .v665726 (.v688623 w119464.1 w119464.2 f)
    (by rw [w305512]; exact hD i f hf w443008)
  simpa only [w305512] using w918237
theorem proj (hB : B.FG) (a : ℕ) (h : X.w631435 k B) : X.w631435 (k.erase a) (B.map (w314679 a)) := by
  have line : (v657442 (v663444 a) : w943200 p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ v657442 (v663444 a)) ⊓ hyp 1 a).FG := w938530 (hB.sup line) inf_le_left
  have adm : w480725 ((B ⊔ v657442 (v663444 a)) ⊓ hyp 1 a ⊔ B ⊓ v657442 (v663444 a)) := .inl (fg.sup (w938530 hB inf_le_left))
  rw [w354077.w843013]
  refine w216266 fg inf_le_right (B' := B ⊓ v657442 (v663444 a)) inf_le_right ?_
  exact swap (X.w110838 a) (X.w778701 a) (.inl line) (.inl hB) adm (w354077.w814697 (w354077.w818459 a) B)
    (w354077.w788490 (w354077.w818459 a) B) (X.w834862 adm (w354077.w272689 inf_le_right inf_le_right 1))
    (X.w929397 k _).1 (X.w929397 _ k) h
theorem v467638 (hB : B.FG) (a : ℕ) (h : X.w631435 k B) : X.w631435 (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := w938530 hB inf_le_left
  have adm : w480725 (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ v657442 (v663444 a)) :=
    .inl (fg.sup (w938530 (Submodule.fg_span_singleton _) inf_le_right))
  refine w216266 fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ v657442 (v663444 a)) inf_le_right ?_
  refine swap (X.w110838 a).v480196 (X.w198644 a) (.inr (w995239 1 a)) (.inl hB) adm ?_ ?_
    (X.w834862 adm (w354077.w272689 inf_le_right inf_le_right 1)).symm (X.w929397 k _).2
    ⟨(X.w929397 _ k).1.symm, (X.w929397 _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact w354077.w814697 (w354077.w818459 a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact w354077.w788490 (w354077.w818459 a).symm B
theorem w002935 (h : X.w631435 k B) (ι : Type) : w509634 (X.v945348 k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end w631435
end w248723

end w357961.w560388
