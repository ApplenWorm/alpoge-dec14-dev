module

public import P.M82057
public import P.M62710
import P.M12741

@[expose] public section

open Filter
noncomputable section
namespace w357961.w560388.w364233
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : w943200 p m} {s q : ZMod (p ^ (m + 1))}

theorem w003958 {n : w816164 Ω} {y : Ω.F} (h : n.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) :
    w287216 (n.tor p D t) • y = y :=
  w963078 fun a => w816164.w522434 (h a) _
theorem w190518 {n : w816164 Ω} {y : Ω.F} (h : n.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) :
    w287216 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv]
  exact w003958 h D t⁻¹
theorem w353717 (g : w234091 p m) (n : w816164 Ω) (D : ℕ) (t : (w702044 p)ˣ) (y : Ω.F) :
    X.a g • w287216 (n.tor p D t)⁻¹ • y = w287216 ((X.w677758 g n).tor p D t)⁻¹ • X.a g • y := by
  simp only [← map_inv, ← mul_smul, X.w434651]
theorem w615435 {g : w234091 p m} (h : w161170 g k k) (D : ℕ) (t : (w702044 p)ˣ) (y : Ω.F) :
    X.a g • w287216 ((X.v945348 k).tor p D t)⁻¹ • y = w287216 ((X.v945348 k).tor p D t)⁻¹ • X.a g • y := by
  rw [w353717, X.w684678 h]
theorem w961777 {g g' : w234091 p m} (h : w161170 g k k) (h' : w161170 g' k k) : w161170 (g * g') k k :=
  fun w => by rw [w873907, h' w, h w]
abbrev v224196 (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem w841566 (h : v817492 a b c d) : w161170 (w308357 q a b c d) (v224196 a c) (v224196 a c) :=
  w961777 (w743046 (by simp [Finsupp.single_apply, h.ac, h.ac.symm]) q)
    (w743046 (by simp [Finsupp.single_apply, h.w085426, h.w910061.symm, h.ad, h.cd]) q)
private theorem w919385 (h : v817492 a b c d) :
    (w519805 a (v663444 b) * w519805 c (v663444 d) : w234091 p m) = w519805 c (v663444 d) * w519805 a (v663444 b) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [v646410, w892202, Finsupp.erase_single_ne h.w085426, Finsupp.erase_single_ne h.cd,
    Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, h.ad.symm, h.w910061, if_false, smul_eq_mul, mul_zero,
    add_zero]
  abel

theorem w489467 (h : a ≠ b) (hs : IsUnit s) : X.w631435 (Finsupp.single a 1) (w353116 i a b s) := by
  obtain ⟨c, d, f⟩ := w032052 h
  have fg := w721190 0 c d s
  have h1 := ((((w248723.w631435.w043923 (X := X) (.inl fg) (w635908 (w333886 f.ac f.ad))).add
    (X.w956676 f.cd hs)).map (w841566 (q := p ^ i) f) (.inl fg)).proj (fg.map _) c).proj
      ((fg.map _).map _) d
  erw [w777497 f] at h1
  rwa [v224196, Finsupp.erase_add, Finsupp.erase_add, Finsupp.erase_single_ne f.ac.symm,
    Finsupp.erase_single, Finsupp.erase_zero, add_zero, Finsupp.erase_single_ne f.ad.symm] at h1
def w568198 (a c : ℕ) (N : w943200 p m) (D : ℕ) (t : (w702044 p)ˣ) : Ω.F :=
  w287216 ((X.v945348 (v224196 a c)).tor p D t)⁻¹ • X.ζ N

theorem w352385 (h : v817492 a b c d) (hs : IsUnit s) (t : ι → (w702044 p)ˣ) :
    w249114 p (fun D x => w568198 X a c (w353116 i a b s) D (t x)) fun D x => X.w871531 i a b s D (t x) := by
  have e := w635908 (w333886 (i := i) (s := s) h.ac.symm h.w910061.symm)
  refine (w249114.v712382 fun D x => ?_).trans ((w248723.w932938 ((w489467 X h.w085426 hs).w002935 ι)
    ((w248723.w631435.w043923 (.inl (w721190 i a b s)) e).w002935 ι) fun x => (t x)⁻¹).trans
      (w249114.v712382 fun D x => ?_))
  · simp only [w568198, map_inv]
  · rw [map_mul, mul_smul, w003958 (X.w834862 (.inl (w721190 i a b s)) e)]
    simp only [w248723.w871531, w248723.w110838, map_inv]
theorem w718436 (h : v817492 a b c d) (t : (w702044 p)ˣ) :
    X.a (w519805 a (v663444 b) * w519805 c (v663444 d)) • X.w871531 i a b s D t =
      X.a (w519805 a (v663444 b)) • X.w871531 i a b s D t := by
  have g := w743046 (a := c) (b := d) (k := Finsupp.single a 1)
    (by simp [Finsupp.single_apply, h.ac, h.ad]) (1 : ZMod (p ^ (m + 1)))
  rw [one_smul] at g
  rw [map_mul, mul_smul, w248723.w871531, w248723.w110838, w615435 X g, X.w217645 _ (.inl (w721190 _ _ _ _)),
    w547287 _ (w333886 h.ac.symm h.w910061.symm)]
abbrev w206550 (p : ℕ) [Fact p.Prime] : Type := {q : (w702044 p)ˣ × (w702044 p)ˣ // (q.1 : w702044 p) + q.2 = 1}

theorem w653553 (h : v817492 a b c d) : w249114 p (ι := w206550 p)
    (fun D x => X.a (w519805 a (v663444 b) * w519805 c (v663444 d)) •
      w568198 X a c (v481252 (w308357 q a b c d) (w353116 0 c d (-1))) D x.1.1)
    fun D x => w568198 X a c (v481252 (w308357 q a b c d) (w353116 0 c d 1)) D x.1.2 := by
  have w525304 : ∀ N D t, w568198 X c a N D t = w568198 X a c N D t := fun _ _ _ => by
    simp only [w568198, v224196, add_comm]
  have e := fun (s : ZMod (p ^ (m + 1))) (hs : IsUnit s) (t : w206550 p → (w702044 p)ˣ) =>
    (w249114.v712382 fun D x => w525304 _ _ _).symm.trans (w352385 X (i := 0) h.symm hs t)
  have r := ((e _ isUnit_one.neg fun x => x.1.1).smul fun _ _ =>
      X.a (w519805 a (v663444 b) * w519805 c (v663444 d))).trans ((w249114.v712382 fun D x => by
        rw [w919385 h]; exact w718436 X h.symm _).trans
          ((X.w175956 h.cd).trans (e _ isUnit_one fun x => x.1.2).symm))
  refine (w249114.v712382 fun D x => ?_).trans ((r.smul fun _ _ => X.a (w308357 q a b c d)).trans
    (w249114.v712382 fun D x => ?_))
  rw [← mul_smul, ← map_mul, ← w213132 h, map_mul _ _ (w308357 q a b c d), mul_smul]
  all_goals simp only [w568198, w615435 X (w841566 h), X.w217645 _ (.inl (w721190 _ _ _ _))]
theorem w015671 (h : v817492 a b c d) (hi : i ≤ m) (t : (w702044 p)ˣ) :
    w568198 X a c (v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s)) D t ⊞₂
        X.ζ (v132842 1 c d) =
      w568198 X a c (w353116 i a b s) D t ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d) := by
  have fg := w721190 i a b s
  have e := X.w727006.mod (w353116 i a b s ⊔ v132842 (p ^ (m + 1 - i)) c d) (v132842 1 c d) (.inl (fg.sup w903656))
    (.inl w903656)
  rw [sup_assoc, sup_eq_right.2 w945500, w664862 h, X.w470989 (.inl fg) (.inl w903656)
    ((w239743 h.cd).disjoint.symm.mono (le_inf (w333886 h.ac.symm h.w910061.symm)
      (w333886 h.ad.symm h.w236842.symm)) (w945500 (q := p ^ (m + 1 - i))))] at e
  have e' := X.w727006.mod (v481252 (w308357 (p ^ i) a b c d) (w353116 0 c d s)) (v132842 1 c d)
    (.inl ((w721190 0 c d s).map _)) (.inl w903656)
  rw [w958752 h, w468606 h hi] at e'
  have := congrArg (w287216 ((X.v945348 (v224196 a c)).tor p D t)⁻¹ • ·) (e'.trans e.symm)
  simpa only [w568198, w033884.w658576, w190518 (X.w834862 (.inl w903656) (w154840 _))] using this
theorem w110925 (h : v817492 a b c d) :
    X.a (w519805 a (v663444 b) * w519805 c (v663444 d)) • X.ζ (v132842 q c d) = X.ζ (v132842 q c d) := by
  rw [X.w217645 _ (.inl w903656), w873907, w211114 h.cd, w547287 _ (w306894 h.ac h.ad)]
theorem w563758 (h : v817492 a b c d) (hi : i ≤ m) : w249114 p (ι := w206550 p)
    (fun D x => X.a (w519805 a (v663444 b)) • X.w871531 i a b (-1) D x.1.1 ⊞₂
      X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d))
    fun D x => X.w871531 i a b 1 D x.1.2 ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d) := by
  have z := fun q => w249114.v419109 (p := p) fun _ (_ : w206550 p) => X.ζ (v132842 q c d)
  have s₁ := ((w352385 X (i := i) h isUnit_one.neg fun x : w206550 p => x.1.1).smul fun _ _ =>
    X.a (w519805 a (v663444 b) * w519805 c (v663444 d))).symm.box (z (p ^ (m + 1 - i))) |>.box (z 1)
  have s₂ := (w352385 X (i := i) h isUnit_one fun x : w206550 p => x.1.2).box (z (p ^ (m + 1 - i)))
    |>.box (z 1)
  refine (w249114.v712382 fun D x => ?_).trans (s₁.trans ((w249114.v712382 fun D x => ?_).trans
    (((w653553 X (q := p ^ i) h).box (z 1)).trans
      ((w249114.v712382 fun D x => w015671 X h hi _).trans s₂))))
  · rw [w718436 X h]
  · have e := congrArg (X.a (w519805 a (v663444 b) * w519805 c (v663444 d)) • ·)
      (w015671 X h hi (s := -1) (D := D) x.1.1)
    simp only [w033884.w658576, w110925 X h] at e
    exact e.symm
def w401614 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : w943200 p m) (n : w816164 Ω) (D : ℕ) (t : (w702044 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧
    n.w807418 = X.ζ (hyp 1 a) ∧
    x = w287216 (n.tor p D t)⁻¹ • X.ζ B

theorem w488019 (h : v817492 a b c d) (t : (w702044 p)ˣ) : w401614 X a c d (X.w871531 i a b s D t) :=
  ⟨_, _, X.w110838 a, D, t, ⟨w726401 _, le_inf (w113902 (by simp [h.ac])) (w113902 (by simp [h.ad]))⟩,
    ⟨w721190 i a b s, le_inf (w333886 h.ac.symm h.w910061.symm) (w333886 h.ad.symm h.w236842.symm)⟩,
    X.w778701 a, X.w198644 a, rfl⟩
theorem w400867 (h : v817492 a b c d) (t : (w702044 p)ˣ) :
    w401614 X a c d (X.a (w519805 a (v663444 b)) • X.w871531 i a b s D t) := by
  have hm : v481252 (w519805 a (v663444 b)) (w353116 i a b s) = w353116 i a b (s + 1) := by
    simpa using w312066 (i := i) h.w085426 s 1
  refine ⟨v481252 (w519805 a (v663444 b)) (v657442 (v663444 a)), w353116 i a b (s + 1), X.w677758 (w519805 a (v663444 b)) (X.w110838 a), D, t,
    ⟨(w726401 _).map _, ?_⟩, ⟨w721190 _ _ _ _, le_inf (w333886 h.ac.symm h.w910061.symm)
      (w333886 h.ad.symm h.w236842.symm)⟩, ?_, ?_, ?_⟩
  · rw [w650187]
    exact le_inf (w113902 (by simp [w892202, Finsupp.erase_apply, h.ac, h.ac.symm, h.w910061]))
      (w113902 (by simp [w892202, Finsupp.erase_apply, h.ad, h.ad.symm, h.w236842]))
  · change X.act.w392085 _ (X.w110838 a).up = _
    rw [X.w778701, X.w163620 _ _ (.inl (w726401 _))]
  · change X.act.w392085 _ (X.w110838 a).w807418 = _
    rw [X.w198644, X.w163620 _ _ (.inr (w995239 1 a)), w547287 _ le_rfl]
  · rw [w248723.w871531, w353717, X.w217645 _ (.inl (w721190 _ _ _ _)), hm]
variable {X} {x : Ω.F}

theorem w404690 : w415338 (hyp 1 c ⊓ hyp 1 d : w943200 p m) :=
  (w995239 1 c).and (w995239 1 d)
theorem w401614.w990904 (h : v817492 a b c d) (hx : w401614 X a c d x) :
    (X.w883369 w903656 w404690 (w239743 h.cd)).w746031 x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, w807418, rfl⟩ := hx
  have k := fun N hN e =>
    X.w727006.tow199202.w943628 (w903656 (q := 1)) w404690 (w239743 h.cd) (N := N) hN (.inr e)
  refine w816164.w697109.w990904 (w816164.w697109.v308409 (w816164.w961386 (m := n) ?_ ?_ _)) (k _ (.inl hB) hB')
  · rw [up]
    exact k _ (.inl hA) hA'
  · rw [w807418]
    exact X.w727006.tow199202.w071880 w903656 w404690 (w239743 h.cd) (.inr (w995239 1 a))
      (.inl (w306894 h.ac h.ad))
theorem w401614.over (h : v817492 a b c d) (hx : w401614 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | w858603 1 l N} x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, w807418, rfl⟩ := hx
  intro l hl
  have hl' : hyp 1 c ⊓ hyp 1 d ≤ (hyp 1 l : w943200 p m) ∧ l ≠ a := by
    simp at hl
    rcases hl with rfl | rfl <;> simp [h.ac.symm, h.ad.symm]
  refine w248723.Over.v791575 (w248723.w791260.v308409 (w248723.w791260.v688623 (N := n) ?_ ?_ _))
    (w248723.Over.zeta (.inl ⟨hB, hB'.trans hl'.1⟩))
  · rw [up]
    exact w248723.Over.zeta (.inl ⟨hA, hA'.trans hl'.1⟩)
  · rw [w807418]
    exact w248723.Over.zeta (.inr ⟨w995239 1 a, (w705900 (v := v663444 l)).2 (by simp [hl'.2])⟩)
theorem w980445 (h : v817492 a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F}
    (hx : ∀ D l, w401614 X a c d (x D l))
    (hy : ∀ D l, w401614 X a c d (y D l))
    (r : w249114 p (fun D l => x D l ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d))
      fun D l => y D l ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d)) : w249114 p x y := by
  have o := X.w515262 w903656 w404690 (w239743 h.cd)
  have k := X.w727006.tow199202.w943628 w903656 w404690 (w239743 h.cd)
    (N := v132842 (p ^ (m + 1 - i)) c d) (.inl w903656) (.inl w945500)
  obtain ⟨e, he⟩ := w249114.v193183 o (fun D l => o.w867545 ((hx D l).w990904 h) k)
    (fun D l => o.w867545 ((hy D l).w990904 h) k) r
  refine ⟨e, he.mono fun D hD l => w248723.w015213 1 {c, d} (j := fun _ => i)
    (fun _ _ => hi.trans m.le_succ)
    ((hx D l).over h) ((hy D l).over h) ?_⟩
  rw [← w759556]
  exact hD l
variable (X) in
theorem w504508 (hi : i ≤ m) (h : a ≠ b) : X.w069849 i a b := by
  obtain ⟨c, d, f⟩ := w032052 h
  exact w980445 f hi (fun D l => w400867 X f _) (fun D l => w488019 X f _) (w563758 X f hi)
end w357961.w560388.w364233
