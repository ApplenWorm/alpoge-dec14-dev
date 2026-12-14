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

theorem w003958 {n : w816164 Ω} {y : Ω.F} (h : n.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) : w287216 (n.tor p D t) • y = y :=
  w963078 fun a => w816164.w522434 (h a) _

theorem w190518 {n : w816164 Ω} {y : Ω.F} (h : n.w746031 y) (D : ℕ) (t : (w702044 p)ˣ) : w287216 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, w003958 h]

theorem w353717 (g : w234091 p m) (n : w816164 Ω) (D : ℕ) (t : (w702044 p)ˣ) (y : Ω.F) :
    X.a g • w287216 (n.tor p D t)⁻¹ • y = w287216 ((X.w677758 g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.w434651, mul_smul]

theorem w615435 {g : w234091 p m} (h : w161170 g k k) (D : ℕ) (t : (w702044 p)ˣ) (y : Ω.F) :
    X.a g • w287216 ((X.v945348 k).tor p D t)⁻¹ • y = w287216 ((X.v945348 k).tor p D t)⁻¹ • X.a g • y := by
  rw [w353717, X.w684678 h]

theorem w961777 {g g' : w234091 p m} (h : w161170 g k k) (h' : w161170 g' k k) : w161170 (g * g') k k := fun w => by
  rw [w873907, h' w, h w]

abbrev v224196 (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem w841566 (h : v817492 a b c d) : w161170 (w308357 q a b c d) (v224196 a c) (v224196 a c) :=
  w961777 (w743046 (by simp [h.ac, h.ac.symm]) q)
    (w743046 (by simp [h.w085426.symm, h.w910061, h.ad.symm, h.cd.symm]) q)

theorem w489467 (h : a ≠ b) (hs : IsUnit s) : X.w631435 (Finsupp.single a 1) (w353116 i a b s) := by
  obtain ⟨c, d, h⟩ := w032052 h
  have f₀ : X.w631435 (v224196 a c) (w353116 0 c d s) := .add
    (.w043923 (.inl (w721190 _ _ _ _)) (w635908 (w333886 h.ac h.ad))) (X.w956676 h.cd hs)
  have f₁ := f₀.map (w841566 (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (w721190 _ _ _ _))
  have fg := (w491067 (g := w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (w721190 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((v224196 a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [w777497 h, e] at f₂

def w568198 (a c : ℕ) (N : w943200 p m) (D : ℕ) (t : (w702044 p)ˣ) : Ω.F := w287216 ((X.v945348 (v224196 a c)).tor p D t)⁻¹ • X.ζ N

theorem w352385 (h : v817492 a b c d) (hs : IsUnit s) (t : ι → (w702044 p)ˣ) :
    w249114 p (fun D x => w568198 X a c (w353116 i a b s) D (t x)) fun D x => X.w871531 i a b s D (t x) := by
  have k : (X.v945348 (Finsupp.single c 1)).w746031 (X.ζ (w353116 i a b s)) :=
    X.w834862 (.inl (w721190 _ _ _ _)) (w635908 (w333886 h.ac.symm h.w910061.symm))
  have := w248723.w932938 ((w489467 X (i := i) h.w085426 hs).w002935 ι) (w509634.w574338 fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, w003958 k] at this
  simp only [map_inv (w816164.tor _ _ _)] at this
  exact this

theorem w718436 (h : v817492 a b c d) (t : (w702044 p)ˣ) :
    X.a (w519805 a (v663444 b) * w519805 c (v663444 d)) • X.w871531 i a b s D t = X.a (w519805 a (v663444 b)) • X.w871531 i a b s D t := by
  have g : w161170 (w519805 c (v663444 d : w617383 p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using w743046 (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, w248723.w871531, w248723.w110838, w615435 X g, X.w217645 _ (.inl (w721190 _ _ _ _)),
    w547287 _ (w333886 h.ac.symm h.w910061.symm)]

abbrev w206550 (p : ℕ) [Fact p.Prime] : Type := {q : (w702044 p)ˣ × (w702044 p)ˣ // (q.1 : w702044 p) + q.2 = 1}

theorem w653553 (h : v817492 a b c d) : w249114 p (ι := w206550 p)
    (fun D x => X.a (w519805 a (v663444 b) * w519805 c (v663444 d)) • w568198 X a c (v481252 (w308357 q a b c d) (w353116 0 c d (-1))) D x.1.1)
    fun D x => w568198 X a c (v481252 (w308357 q a b c d) (w353116 0 c d 1)) D x.1.2 := by
  have comm : w519805 a (v663444 b) * w519805 c (v663444 d) = w519805 c (v663444 d) * w519805 a (v663444 b : w617383 p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [v646410, w892202, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.w910061.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : w249114 p (ι := w206550 p)
      (fun D x => X.a (w519805 c (v663444 d) * w519805 a (v663444 b)) • w568198 X c a (w353116 0 c d (-1)) D x.1.1)
      fun D x => w568198 X c a (w353116 0 c d 1) D x.1.2 := by
    refine ((w352385 X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [w718436 X h.symm]
    exact (X.w175956 h.cd).trans (w352385 X h.symm isUnit_one _).symm
  have move : ∀ s D t, w568198 X a c (v481252 (w308357 q a b c d) (w353116 0 c d s)) D t =
      X.a (w308357 q a b c d) • w568198 X c a (w353116 0 c d s) D t := fun s D t => by
    rw [w568198, w568198, show v224196 c a = v224196 a c from add_comm _ _, w615435 X (w841566 h),
      X.w217645 _ (.inl (w721190 _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, w213132 h]
  simp only [map_mul X.a (w308357 q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (w308357 q a b c d)

theorem w015671 (h : v817492 a b c d) (hi : i ≤ m) (t : (w702044 p)ˣ) :
    w568198 X a c (v481252 (w308357 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (w353116 0 c d s)) D t ⊞₂ X.ζ (v132842 1 c d) =
      w568198 X a c (w353116 i a b s) D t ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d) := by
  have fix : ∀ q, w287216 ((X.v945348 (v224196 a c)).tor p D t)⁻¹ • X.ζ (v132842 q c d) = X.ζ (v132842 q c d) := fun q =>
    w190518 (X.w834862 (.inl w903656) (w154840 _)) D t
  have w231040 : Disjoint (w353116 i a b s) (v132842 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (w239743 h.cd).disjoint.symm.mono
      (le_inf (w333886 h.ac.symm h.w910061.symm) (w333886 h.ad.symm h.w236842.symm)) w945500
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), w568198, w568198, ← w033884.w658576, ← w033884.w658576, ← w033884.w658576,
    ← X.w470989 (.inl (w721190 _ _ _ _)) (.inl w903656) w231040,
    X.w727006.mod _ _ (.inl (w491067.2 (w721190 _ _ _ _))) (.inl w903656),
    X.w727006.mod (_ ⊔ _) _ (.inl ((w721190 _ _ _ _).sup w903656)) (.inl w903656), w958752 h, w468606 h hi, w664862 h,
    sup_assoc, sup_eq_right.2 w945500]

theorem w110925 (h : v817492 a b c d) : X.a (w519805 a (v663444 b) * w519805 c (v663444 d)) • X.ζ (v132842 q c d) = X.ζ (v132842 q c d) := by
  rw [X.w217645 _ (.inl w903656), w873907, w211114 h.cd, w547287 _ (w306894 h.ac h.ad)]

theorem w563758 (h : v817492 a b c d) (hi : i ≤ m) : w249114 p (ι := w206550 p)
    (fun D x => X.a (w519805 a (v663444 b)) • X.w871531 i a b (-1) D x.1.1 ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d))
    fun D x => X.w871531 i a b 1 D x.1.2 ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d) := by
  have r := (w653553 X (q := p ^ i) h).box (w249114.v419109 fun _ _ => X.ζ (v132842 1 c d))
  conv at r => enter [2, D, x]; rw [← w110925 X h, ← w033884.w658576]
  simp only [w015671 X h hi, w033884.w658576, w110925 X h] at r
  have l := (w352385 X (i := i) h isUnit_one.neg fun x : w206550 p => x.1.1).smul
    fun _ _ => X.a (w519805 a (v663444 b) * w519805 c (v663444 d))
  simp only [w718436 X h] at l
  exact ((l.symm.box (.v419109 _)).box (.v419109 _)).trans
    (r.trans (((w352385 X h isUnit_one _).box (.v419109 _)).box (.v419109 _)))

def w401614 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : w943200 p m) (n : w816164 Ω) (D : ℕ) (t : (w702044 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.w807418 = X.ζ (hyp 1 a) ∧
    x = w287216 (n.tor p D t)⁻¹ • X.ζ B

theorem w488019 (h : v817492 a b c d) (t : (w702044 p)ˣ) : w401614 X a c d (X.w871531 i a b s D t) :=
  ⟨_, _, X.w110838 a, D, t, ⟨w726401 _, le_inf (w113902 (by simp [h.ac.symm])) (w113902 (by simp [h.ad.symm]))⟩,
    ⟨w721190 _ _ _ _, le_inf (w333886 h.ac.symm h.w910061.symm) (w333886 h.ad.symm h.w236842.symm)⟩,
    X.w778701 a, X.w198644 a, rfl⟩

theorem w400867 (h : v817492 a b c d) (t : (w702044 p)ˣ) : w401614 X a c d (X.a (w519805 a (v663444 b)) • X.w871531 i a b s D t) := by
  refine ⟨v481252 (w519805 a (v663444 b)) (v657442 (v663444 a)), w353116 i a b (s + 1), X.w677758 (w519805 a (v663444 b)) (X.w110838 a), D, t,
    ⟨w491067.2 (w726401 _), ?_⟩,
    ⟨w721190 _ _ _ _, le_inf (w333886 h.ac.symm h.w910061.symm) (w333886 h.ad.symm h.w236842.symm)⟩, ?_, ?_, ?_⟩
  · rw [w650187, w892202]
    exact le_inf (w113902 (by simp [h.ac.symm, h.w910061.symm]))
      (w113902 (by simp [h.ad.symm, h.w236842.symm]))
  · rw [← X.w217645 _ (.inl (w726401 _)), ← X.w778701]; rfl
  · rw [← w547287 (v663444 b) (le_refl (hyp 1 a)), ← X.w217645 _ (.inr (w995239 _ _)), ← X.w198644]; rfl
  · rw [w248723.w871531, w353717, X.w217645 _ (.inl (w721190 _ _ _ _)), ← w312066 h.w085426, one_smul]

variable {X} {x : Ω.F}

theorem w404690 : w415338 (hyp 1 c ⊓ hyp 1 d : w943200 p m) := (w995239 _ _).v467638 (w995239 _ _)

theorem w401614.w990904 (h : v817492 a b c d) (hx : w401614 X a c d x) :
    (X.w883369 w903656 w404690 (w239743 h.cd)).w746031 x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, w807418, rfl⟩ := hx
  have le := fun {N} => X.w727006.tow199202.w943628 (N := N) w903656 w404690 (w239743 h.cd)
  refine w816164.w697109.w990904 (w816164.w697109.v308409 (w816164.w961386 ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact w807418 ▸ X.w727006.tow199202.w071880 w903656 w404690 (w239743 h.cd) (.inr (w995239 _ _))
      (.inl (w306894 h.ac h.ad))

theorem w401614.over (h : v817492 a b c d) (hx : w401614 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | w858603 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, w807418, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : w943200 p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .v791575 (.v308409 (.v688623 ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact w807418 ▸ .zeta (.inr ⟨w995239 _ _, w705900.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem w980445 (h : v817492 a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, w401614 X a c d (x D l))
    (hy : ∀ D l, w401614 X a c d (y D l))
    (r : w249114 p (fun D l => x D l ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d))
      fun D l => y D l ⊞₂ X.ζ (v132842 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (v132842 1 c d)) : w249114 p x y := by
  let n := X.w883369 w903656 w404690 (w239743 h.cd)
  have z : n.w746031 (X.ζ (v132842 (p ^ (m + 1 - i)) c d)) :=
    X.w727006.tow199202.w943628 w903656 w404690 (w239743 h.cd) (.inl w903656) (.inl w945500)
  obtain ⟨e, he⟩ := w249114.v193183 n.w224517 (fun D l => n.w224517.w867545 ((hx D l).w990904 h) z)
    (fun D l => n.w224517.w867545 ((hy D l).w990904 h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine w248723.w015213 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact w759556 (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem w504508 (hi : i ≤ m) (h : a ≠ b) : X.w069849 i a b := by
  obtain ⟨c, d, h⟩ := w032052 h
  exact w980445 h hi (fun _ _ => w400867 X h _) (fun _ _ => w488019 X h _) (w563758 X h hi)

end w357961.w560388.w364233
