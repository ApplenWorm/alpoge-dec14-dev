import P.M59361
noncomputable section
namespace w439130.w618655
namespace w083522
open MvPolynomial w902588
open scoped Classical

section
variable (hD : w081967) (hT : w285275) (w513159 : w300994) (hP : w975403) (hR : v208099)
variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
include hD hT w513159 hP hR

theorem w414792 (hC : w628217 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) (hψ : w490344 Γ C ψ) :
    w490344 Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, w757562, w162464, w003901⟩ := w483221 hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, w654577, he⟩ := hφ.1
  obtain ⟨e', w297476, w681963⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, w654577.add w297476, fun π x =>
    ((w513159 ℂ _).add _ _).trans (Nat.add_le_add (he π x) (w681963 π x))⟩, ?_⟩
  have w234689 := hC.pull (w215654 Γ)
  have w568061 : w733139 fun p => D ((w215654 Γ).par p) := w757562.comp (w215654 Γ).w050328
  have v1 : w431947 (w562116 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := w892135 (hD.var (Γ := w283858 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : w431947 (w562116 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := w892135 (hD.var (Γ := w283858 Γ) fun _ => Bool × B) fun _ w => (false, w)
  have w326395 : w431947 (w562116 Γ) (fun _ => B) fun _ x => x.1.2 := w431947.pull (hD.var _) (Hom.w642841 (w283858 Γ) _)
  have w047994 := w548030 hD hP w568061 v1 true
  have w413276 := w548030 hD hP w568061 v1 false
  have w260135 := w548030 hD hP w568061 v2 true
  have w565278 := w548030 hD hP w568061 v2 false
  have Z := fun {r} (hr : v441779 (w562116 Γ) r) => w820919 hD hT hP w234689 hr
  refine v282432.congr (w068959 hD (Γ := w283858 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).v602622 (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).v602622 (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (w455305 (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (w455305 (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (w455305 (D p.1) (fun m => v (true, true, m)) * w455305 (D p.1) (fun m => v (false, false, m)) +
        w455305 (D p.1) (fun m => v (false, true, m)) * w455305 (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (w455305 (D p.1) (fun m => v (true, false, m)) * w455305 (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).v602622 p.2 x.2)
    (hD.and (w965288 hD (hφ.pull (w215654 Γ)) w568061 v1) (hD.and (w965288 hD (hψ.pull (w215654 Γ)) w568061 v2)
      (hD.and (hD.not (Z w413276)) (hD.and (hD.not (Z w565278))
        (w076063 hD hT hP w234689 (w827998 hT (w843360 hT w047994 w565278) (w843360 hT w260135 w413276)) (w843360 hT w413276 w565278)
          (w548030 hD hP (w733139.snd w733139.id') w326395 true) (w548030 hD hP (w733139.snd w733139.id') w326395 false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, w617143, w020316⟩ := w344566 hR hP (hn p.1 x.1) (w162464 p.1 x.1) (w003901 p.1 x.1)
    refine ⟨v, e1, e2, w617143, w020316, ?_⟩
    rw [← h, e1, e2, w523303.v602622, w523303.v602622, eq_comm, w457113 w617143 w020316]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, w617143, w020316, h⟩
    rw [e1, e2, w523303.v602622, w523303.v602622, w457113 w617143 w020316, ← h]
    simp only [map_add, map_mul]

theorem w272619 (hC : w628217 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) (hψ : w490344 Γ C ψ) :
    w490344 Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, w757562, w162464, w003901⟩ := w483221 hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, w654577, he⟩ := hφ.1
  obtain ⟨e', w297476, w681963⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, w654577.add w297476, fun π x =>
    ((w513159 ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (w681963 π x))⟩, ?_⟩
  have w234689 := hC.pull (w215654 Γ)
  have w568061 : w733139 fun p => D ((w215654 Γ).par p) := w757562.comp (w215654 Γ).w050328
  have v1 : w431947 (w562116 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := w892135 (hD.var (Γ := w283858 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : w431947 (w562116 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := w892135 (hD.var (Γ := w283858 Γ) fun _ => Bool × B) fun _ w => (false, w)
  have w326395 : w431947 (w562116 Γ) (fun _ => B) fun _ x => x.1.2 := w431947.pull (hD.var _) (Hom.w642841 (w283858 Γ) _)
  have w047994 := w548030 hD hP w568061 v1 true
  have w413276 := w548030 hD hP w568061 v1 false
  have w260135 := w548030 hD hP w568061 v2 true
  have w565278 := w548030 hD hP w568061 v2 false
  refine v282432.congr (w068959 hD (Γ := w283858 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).v602622 (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).v602622 (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (w455305 (D p.1) (fun m => v (true, true, m)) * w455305 (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (w455305 (D p.1) (fun m => v (true, false, m)) * w455305 (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).v602622 p.2 x.2)
    (hD.and (w965288 hD (hφ.pull (w215654 Γ)) w568061 v1) (hD.and (w965288 hD (hψ.pull (w215654 Γ)) w568061 v2)
        (w076063 hD hT hP w234689 (w843360 hT w047994 w260135) (w843360 hT w413276 w565278)
          (w548030 hD hP (w733139.snd w733139.id') w326395 true) (w548030 hD hP (w733139.snd w733139.id') w326395 false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := w344566 hR hP (hn p.1 x.1) (w162464 p.1 x.1) (w003901 p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, w523303.v602622, w523303.v602622, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, w523303.v602622, w523303.v602622, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem w404419 (hC : w628217 Γ C) {φ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) : w490344 Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, w757562, w162464, -⟩ := w483221 hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, w654577, he⟩ := hφ.1
  refine ⟨⟨e, w654577, fun π x => ((w513159 ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have w234689 := hC.pull (w215654 Γ)
  have w568061 : w733139 fun p => D ((w215654 Γ).par p) := w757562.comp (w215654 Γ).w050328
  have v1 : w431947 (w562116 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := w892135 (hD.var (Γ := w283858 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have w326395 : w431947 (w562116 Γ) (fun _ => B) fun _ x => x.1.2 := w431947.pull (hD.var _) (Hom.w642841 (w283858 Γ) _)
  refine v282432.congr (w068959 hD (Γ := w283858 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).v602622 (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (w455305 (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (w455305 (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).v602622 p.2 x.2)
    (hD.and (w965288 hD (hφ.pull (w215654 Γ)) w568061 v1)
        (w076063 hD hT hP w234689 (w548030 hD hP w568061 v1 false) (w548030 hD hP w568061 v1 true)
          (w548030 hD hP (w733139.snd w733139.id') w326395 true) (w548030 hD hP (w733139.snd w733139.id') w326395 false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := w344566 hR hP (hn p.1 x.1) (w162464 p.1 x.1) (w162464 p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, w523303.v602622, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, w523303.v602622, inv_div, ← h]

end
end w083522
end w439130.w618655

