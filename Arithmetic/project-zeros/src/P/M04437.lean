module
public import P.M62123
public import P.M84813
public import P.M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w302271
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field
open w357961.w080701.w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w611200 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ q₁ : ℕ} [NeZero q₀]
    [NeZero q₁] {q : ι → ℕ} [∀ z, NeZero (q z)] (X₀ : w131897 → w778835 E.w.D q₀) (X₁ : w131897 → w778835 E.w.D q₁)
    (X : ∀ z, w131897 → w778835 E.w.D (q z)) (h : w369767 (fun o => (X₀ o, X₁ o, fun z => X z o))) :
    E.w295295 (w946805 X₀ X₁ X) := by
  let e : (∀ i, w778835 E.w.D (w814766 q₀ q₁ q i)) ≃ w778835 E.w.D q₀ × w778835 E.w.D q₁ × (∀ z, w778835 E.w.D (q z)) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd)
  have hu := w523873 h e.symm
  unfold w541013.w295295
  convert hu using 2 with o
  funext i
  rcases i with _ | _ | z <;> rfl

theorem w489166 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e N : ℕ} [NeZero N] (w795422 : r ≤ e)
    (A : w131897 → w778835 E.w.D (E.P ^ r)) (H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (V : w131897 → w778835 E.w.D N)
    (T : ι → w131897 → w778835 E.w.D (E.P ^ e)) (h : w369767 (fun o => ((A o, H' o), (V o, fun z => T z o)))) :
    w369767 (fun o => (V o, (fun j => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))),
      fun z => T z o)) := by
  obtain ⟨w184933, w778637, hI⟩ := w250976.1 h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      w369767 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (v476373.w815037 A H' w184933).1
  have hW := key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' w795422])
  have w990265 : w704569 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) :
      ZMod (E.P ^ e * E.Υ ^ 4))) (v908891 A H') := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    simp only [h1, h2]
  have w458667 := hI.mono w990265 (w656511 _)
  have hp := w250976.2 ⟨hW, w778637, w458667⟩
  let e' : w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × (w778835 E.w.D N × (ι → w778835 E.w.D (E.P ^ e))) ≃
      w778835 E.w.D N × w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → w778835 E.w.D (E.P ^ e)) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact w523873 hp e'

theorem w392803 (E : w541013 L) {r q : ℕ} [NeZero q] (hd : E.P ^ r ∣ q) (X : w131897 → w778835 E.w.D q) (o : w131897)
    (j : E.w.D) : E.v163401 r (fun ω j => -X ω j) o j = -ZMod.castHom hd (ZMod (E.P ^ r)) (X o j) := by
  rw [w338991.w662881, v220082 hd, map_neg]

theorem w938116 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (w795422 : r ≤ e)
    (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
    (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e))
    (hU : w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.w295295 (w946805 (q := fun _ => E.P ^ e) (E.w947723 X Y)
        (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have w469865 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ w795422) _
  have w579870 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ w795422
  let lift : w778835 E.w.D (E.P ^ e) → w778835 E.w.D (E.P ^ e * E.Υ ^ 2) := fun y j => (((y j).val : ℕ) : ZMod _)
  let w130799 : w131897 → (w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → w778835 E.w.D (E.P ^ e))) ×
      w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((Y ω, H ω, fun z => T z ω), H' ω)
  have h0 : w369767 (v908891 X w130799) := w523873 hU (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hR, hI⟩ := w250976.1 h0
  obtain ⟨hU', hI'⟩ := hI.w381272 hX (fun x => Equiv.addRight (lift x.1.1))
  have h1 := w250976.2 ⟨hU', hR, hI'⟩
  let c2 : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) →+ w778835 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom w469865 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let c0 : w778835 E.w.D (E.P ^ e) →+ w778835 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom w579870 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × ((w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → w778835 E.w.D (E.P ^ e))) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → w778835 E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.1 + c0 x.2.1.1, x.2.2), (x.1, x.2.1.2.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      abel)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, u, t⟩
    have hs : ∀ j, ∃ y, ZMod.castHom w579870 (ZMod (E.P ^ r)) y = a j + c2 u j := fun j =>
      ZMod.ringHom_surjective _ _
    choose y hy using hs
    refine ⟨(u, ((y, 0, t), h')), ?_⟩
    have hc : c0 y = a + c2 u := funext hy
    show ((-c2 u + c0 y, h'), (u, t)) = ((a, h'), (u, t))
    rw [hc]
    congr 2
    abel
  have h2 := w369767.comp h1 (w904530 f hsurj)
  have h3 : w369767 (fun o => ((E.v163401 r (fun ω j => -X ω j) o, H' o), (E.w947723 X Y o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.v163401 r (fun ω j => -X ω j) o j =
      -ZMod.castHom w469865 (ZMod (E.P ^ r)) (X o j + (((Y o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) +
      ZMod.castHom w579870 (ZMod (E.P ^ r)) (Y o j)
    rw [w392803 E w469865, map_add, map_natCast, v220082 w579870]
    ring
  exact w611200 E _ _ T (w489166 E w795422 _ H' _ T h3)

theorem w537632 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (w795422 : r ≤ e)
    (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
    (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e))
    (hU : w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.w295295 (w946805 (q := fun _ => E.P ^ e) (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have w469865 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ w795422) _
  have w579870 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ w795422
  let lift : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) → w778835 E.w.D (E.P ^ e * E.Υ ^ 4) :=
    fun x j => (((x j).val : ℕ) : ZMod _)
  let w130799 : w131897 → (w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → w778835 E.w.D (E.P ^ e))) ×
      w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((X ω, fun z => T z ω), H' ω)
  let e₁ : ((w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → w778835 E.w.D (E.P ^ e))) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      (w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      ((w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → w778835 E.w.D (E.P ^ e))) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun x => ((x.1.2.1, x.1.2.2.1), ((x.1.1, x.1.2.2.2), x.2)),
      invFun := fun x => ((x.2.1.1, x.1.1, x.1.2, x.2.1.2), x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : w369767 (v908891 (v908891 Y H) w130799) := w523873 hU e₁
  obtain ⟨w821971, hR, hI⟩ := w250976.1 h0
  have hres := w605544.w162601 E r w579870 Y H w821971
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      w369767 (fun o (j : E.w.D) => (((E.v163401 r Y o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (v476373.w815037 (E.v163401 r Y) H hres).1
  have w594193 : w369767 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' w795422])
  have w990265 : w704569 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) (v908891 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.v163401 r Y ω = E.v163401 r Y ω' := by
      funext j
      rw [w338991.w662881, w338991.w662881, h1]
    funext j
    show (((E.v163401 r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.v163401 r Y ω' j).val + E.P ^ r * (H ω' j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [h3, h2]
  have hI2 := hI.mono w990265 (w656511 _)
  obtain ⟨hV, w568827⟩ := hI2.w381272 w594193 (fun x => Equiv.addRight (lift x.1.1))
  have h1 := w250976.2 ⟨hV, hR, w568827⟩
  let c2 : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) →+ w778835 E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom w469865 (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × ((w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → w778835 E.w.D (E.P ^ e))) ×
      w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → w778835 E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.2.1.1, x.2.2), (x.1, x.2.1.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk])
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, v, t⟩
    have hs : ∀ j, ∃ x, ZMod.castHom w469865 (ZMod (E.P ^ r)) x = -a j := fun j => ZMod.ringHom_surjective _ _
    choose x hx using hs
    refine ⟨(v, ((x, t), h')), ?_⟩
    have hc : c2 x = -a := funext hx
    show ((-c2 x, h'), (v, t)) = ((a, h'), (v, t))
    rw [hc, neg_neg]
  have h2 := w369767.comp h1 (w904530 f hsurj)
  have h3 : w369767 (fun o => ((E.v163401 r (fun ω j => -X ω j) o, H' o),
      (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.v163401 r (fun ω j => -X ω j) o j = -ZMod.castHom w469865 (ZMod (E.P ^ r)) (X o j)
    exact w392803 E w469865 X o j
  exact w611200 E _ _ T (w489166 E w795422 _ H' _ T h3)

end w920300.w541013.w302271

end
