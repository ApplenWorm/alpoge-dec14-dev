import P.M79422
noncomputable section
namespace w439130.w618655
namespace w083522
open MvPolynomial w902588
open scoped Classical

abbrev B := Bool × ℕ × ℕ

def w145043 (Γ : w289150) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.v498322 W) (Γ.v498322 W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, w733139.w614719 w733139.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem w892135 {Γ : w289150} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : w431947 Γ W' a)
    (f : ∀ π, W π → W' π) : w431947 Γ W fun π x w => a π x (f π w) := w537421.pull h (w145043 Γ f)

theorem w052455 (hD : w081967) {Γ : w289150} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : v282432 (Γ.v952775 W) fun π x => R π x.1 x.2) : v282432 Γ fun π x => ∀ a, R π x a :=
  hD.w416830 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.v952775 W)) ha

theorem w068959 (hD : w081967) {Γ : w289150} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : v282432 (Γ.v952775 W) fun π x => R π x.1 x.2) : v282432 Γ fun π x => ∃ a, R π x a :=
  hD.w922488 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.v952775 W)) ha

abbrev v441779 (Γ : w289150) (p : ∀ π, Γ.X π → MvPolynomial (Fin 2) ℂ) : Prop :=
  w537421 (Γ.v952775 fun _ => Fin 2) fun π x => eval x.2 (p π x.1)

section
variable {Γ : w289150}

theorem w315584 (hD : w081967) (hP : w975403) {D : Γ.P → ℕ} (w757562 : w733139 D) {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (hy : w431947 Γ (fun _ => ℕ × ℕ) y) : v441779 Γ fun π x => w455305 (D π) (y π x) :=
  hP.w780666 (Γ := Γ.v952775 fun _ => Fin 2) w757562 (w431947.pull hy (Hom.w642841 Γ _)) (hD.var _)

theorem w548030 (hD : w081967) (hP : w975403) {D : Γ.P → ℕ} (w757562 : w733139 D) {y : ∀ π, Γ.X π → B → ℂ}
    (hy : w431947 Γ (fun _ => B) y) (b : Bool) : v441779 Γ fun π x => w455305 (D π) fun m => y π x (b, m) :=
  w315584 hD hP w757562 (w892135 hy fun _ m => (b, m))

theorem w843360 (hT : w285275) {p q} (hp : v441779 Γ p) (hq : v441779 Γ q) : v441779 Γ fun π x => p π x * q π x :=
  w537421.congr (hT.mul hp hq) fun _ _ => map_mul _ _ _

theorem w827998 (hT : w285275) {p q} (hp : v441779 Γ p) (hq : v441779 Γ q) : v441779 Γ fun π x => p π x + q π x :=
  w537421.congr (hT.add hp hq) fun _ _ => map_add _ _ _

theorem w265456 (hT : w285275) {p q} (hp : v441779 Γ p) (hq : v441779 Γ q) : v441779 Γ fun π x => p π x - q π x :=
  w537421.congr (hT.sub hp hq) fun _ _ => map_sub _ _ _

theorem w767229 {a : ∀ π, Γ.X π → ℂ} (ha : w537421 Γ a) : v441779 Γ fun π x => MvPolynomial.C (a π x) :=
  w537421.congr (w537421.pull ha (Hom.w642841 Γ _)) fun _ _ => eval_C _

theorem w820919 (hD : w081967) (hT : w285275) (hP : w975403) {C : ∀ π, Γ.X π → w523303} (hC : w628217 Γ C) {p}
    (hp : v441779 Γ p) : v282432 Γ fun π x => aeval (C π x).z (p π x) = 0 :=
  v282432.congr (w052455 hD (R := fun π x a => (C π x).w662836 a → eval a (p π x) = 0) (hD.imp hC.2 (hT.eq hp hT.zero)))
    fun π x => hP.null _ _

theorem w120173 {K : Type} [Field K] (a b c d : K) : a / b = c / d ↔ (b = 0 ∧ d = 0) ∨
    (b = 0 ∧ d ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ d = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ d ≠ 0 ∧ a * d - c * b = 0) := by
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne d 0 with hd | hd
  · simp [hb, hd]
  · simp [hb, hd, eq_comm (a := (0 : K)), div_eq_zero_iff]
  · simp [hb, hd, div_eq_zero_iff]
  · simp [hb, hd, div_eq_div_iff hb hd, sub_eq_zero]

theorem w076063 (hD : w081967) (hT : w285275) (hP : w975403) {C : ∀ π, Γ.X π → w523303} (hC : w628217 Γ C)
    {p q p' q'} (hp : v441779 Γ p) (hq : v441779 Γ q) (hp' : v441779 Γ p') (hq' : v441779 Γ q') :
    v282432 Γ fun π x => aeval (C π x).z (p π x) / aeval (C π x).z (q π x) =
      aeval (C π x).z (p' π x) / aeval (C π x).z (q' π x) := by
  have Z := fun {r} (hr : v441779 Γ r) => w820919 hD hT hP hC hr
  refine v282432.congr (hD.or (hD.and (Z hq) (Z hq')) (hD.or (hD.and (Z hq) (hD.and (hD.not (Z hq')) (Z hp')))
    (hD.or (hD.and (hD.not (Z hq)) (hD.and (Z hq') (Z hp)))
      (hD.and (hD.not (Z hq)) (hD.and (hD.not (Z hq')) (Z (w265456 hT (w843360 hT hp hq') (w843360 hT hp' hq))))))))
    fun π x => ?_
  rw [w120173]
  simp only [map_sub, map_mul, ne_eq]

theorem w798939 (hD : w081967) (hT : w285275) (hP : w975403) {C : ∀ π, Γ.X π → w523303} (hC : w628217 Γ C)
    {D D' : Γ.P → ℕ} (w757562 : w733139 D) (w037780 : w733139 D') {y y' : ∀ π, Γ.X π → B → ℂ} (hy : w431947 Γ (fun _ => B) y)
    (hy' : w431947 Γ (fun _ => B) y') : v282432 Γ fun π x => (C π x).v602622 (D π) (y π x) = (C π x).v602622 (D' π) (y' π x) :=
  w076063 hD hT hP hC (w548030 hD hP w757562 hy true) (w548030 hD hP w757562 hy false) (w548030 hD hP w037780 hy' true)
    (w548030 hD hP w037780 hy' false)

theorem w965288 (hD : w081967) {C : ∀ π, Γ.X π → w523303} {φ : ∀ π x, (C π x).K} (h : w490344 Γ C φ) {D : Γ.P → ℕ}
    (w757562 : w733139 D) {y : ∀ π, Γ.X π → B → ℂ} (hy : w431947 Γ (fun _ => B) y) :
    v282432 Γ fun π x => φ π x = (C π x).v602622 (D π) (y π x) :=
  hD.subst (R := fun π x v => φ π x = (C π x).v602622 (D π) v) (h.2.pull (((Hom.v419109 Γ).v200066 w757562).v952775 _)) hy

end

theorem w909495 (D : ℕ) : w455305 D (fun _ => 0) = 0 := by simp [w455305]

theorem w860808 (hR : v208099) (hP : w975403) (C : w523303) (n : ℕ) (hn : C.w943908 n) (f : C.K) (D : ℕ)
    (hD : w668302 ℂ f + (n + 1) ^ 2 ≤ D) : ∃ y, f = C.v602622 D y ∧ aeval C.z (w455305 D fun m => y (false, m)) ≠ 0 := by
  by_cases hf : f = 0
  · refine ⟨fun q : B => if q.1 then 0 else (1 : MvPolynomial (Fin 2) ℂ).coeff
      (Finsupp.equivFunOnFinite.symm ![q.2.1, q.2.2]), ?_⟩
    have h1 : w455305 D (fun m => (1 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = 1 :=
      hP.w069986 1 D fun j => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _
    simp only [Bool.false_eq_true, ite_false, ite_true, w523303.v602622, h1, w909495, map_zero, map_one, zero_div, hf]
    exact ⟨trivial, one_ne_zero⟩
  · obtain ⟨y, hy⟩ := (hR C n hn).2 f D hD
    refine ⟨y, hy, fun h0 => hf ?_⟩
    rw [hy, w523303.v602622, h0, div_zero]

end w083522
end w439130.w618655

