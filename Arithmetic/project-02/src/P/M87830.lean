import P.M59361
noncomputable section
namespace w439130.w618655
namespace w083522
open MvPolynomial w902588
open scoped Classical

abbrev w889322 {Γ : w289150} (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π) : Type 1 :=
  ULift.{1} {f : W π → (C π x).K // ∀ w, ∃ y, f w = (C π x).v602622 (D π) y}

def w005848 {Γ : w289150} (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : w889322 C W D π x) (v : W π × B → ℂ) : Prop :=
  ∀ w, a.down.1 w = (C π x).v602622 (D π) fun m => v (w, m)

theorem w259872 {Γ : w289150} (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : w889322 C W D π x) : ∃ v, w005848 C W D π x a v := by
  choose y hy using a.down.2
  exact ⟨fun q => y q.1 q.2, hy⟩

abbrev w027561 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ) : w289150 :=
  Γ.ext (w889322 C W D) (fun π => W π × B) (w005848 C W D) (w259872 C W D)

abbrev w441591 (Γ : w289150) (W : Γ.P → Type) : w289150 := (Γ.v498322 W).v284890.v952775 fun _ => B

abbrev w484816 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ) : w289150 :=
  (w441591 Γ W).ext (fun q x => w889322 C W D q.1.1 x.1) (fun q => W q.1.1 × B)
    (fun q x a v => w005848 C W D q.1.1 x.1 a v) (fun q x a => w259872 C W D q.1.1 x.1 a)

def w840430 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    Hom (((w027561 Γ C W D).v498322 W).v284890.v952775 fun _ => B) (w484816 Γ C W D) :=
  ⟨fun q => q, w733139.id', fun s => ⟨(s.1.1, s.2), s.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun g => .inl (.inl g)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

def w382873 (Γ : w289150) (W : Γ.P → Type) (W' : (w441591 Γ W).P → Type) : Hom ((w441591 Γ W).v952775 W') Γ :=
  (Hom.w642841 _ _).trans ((Hom.w642841 _ _).trans ((Hom.v509348 _).trans (Hom.v866576 Γ W)))

section
variable (hD : w081967) (hT : w285275) (hP : w975403) (hR : v208099)
variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
include hD hT hP hR

theorem w729801 (hC : w628217 Γ C) {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} (w654577 : w733139 e) (he : ∀ π x, w668302 ℂ (φ π x) ≤ e π)
    (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) ψ, w490344 Γ' (ρ.v539520 C) ψ → v282432 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) :
    w490344 Γ C φ :=
  ⟨⟨e, w654577, he⟩, v282432.congr (h _ (w109499 Γ) _ (w357218 hD hT hP hR (hC.pull (w109499 Γ)) (w733139.snd w733139.id')
    (hD.var (Γ := Γ.v284890) fun _ => B))) fun _ _ => eq_comm⟩

theorem w552190 (hC : w628217 Γ C) {W : Γ.P → Type} {D : Γ.P → ℕ} (w757562 : w733139 D) :
    w765830 (w027561 Γ C W D) ((Hom.w974621 Γ _ _ _ _).v539520 C) W fun _ x => x.2.down.1 := by
  obtain ⟨n, w482155, hn⟩ := hC.1
  refine ⟨⟨fun p => 4 * D p.1 * n p.1, (((w733139.const 4).mul w757562).mul w482155).comp (w733139.v754757 w733139.id'), fun p x => ?_⟩, ?_⟩
  · show w668302 ℂ (x.2.down.1 p.2) ≤ 4 * D p.1 * n p.1
    obtain ⟨y, hy⟩ := x.2.down.2 p.2
    rw [hy]
    exact (hR _ _ (hn p.1 x.1)).1 _ _
  have hb : v282432 ((w441591 Γ W).v952775 fun q => W q.1.1 × B) fun q x =>
      (C q.1.1 x.1.1).v602622 (D q.1.1) (fun m => x.2 (q.1.2, m)) = (C q.1.1 x.1.1).v602622 q.2 x.1.2 :=
    w798939 hD hT hP (hC.pull (w382873 Γ W fun q => W q.1.1 × B))
      (w757562.comp (w382873 Γ W fun q => W q.1.1 × B).w050328) (w733139.snd w733139.id')
      (w892135 (hD.var (Γ := w441591 Γ W) fun q => W q.1.1 × B) fun q m => (q.1.2, m))
      (w431947.pull (hD.var (Γ := (Γ.v498322 W).v284890) fun _ => B) (Hom.w642841 (w441591 Γ W) _))
  have he : v282432 (w484816 Γ C W D) fun q x => x.2.down.1 q.1.2 = (C q.1.1 x.1.1).v602622 q.2 x.1.2 :=
    hD.w620906 (Γ := w441591 Γ W) (Y := fun q x => w889322 C W D q.1.1 x.1) (W := fun q => W q.1.1 × B)
      (r := fun q x a v => w005848 C W D q.1.1 x.1 a v) (h := fun q x a => w259872 C W D q.1.1 x.1 a)
      (R := fun q x a => a.down.1 q.1.2 = (C q.1.1 x.1).v602622 q.2 x.2)
      (R' := fun q x v => (C q.1.1 x.1).v602622 (D q.1.1) (fun m => v (q.1.2, m)) = (C q.1.1 x.1).v602622 q.2 x.2) hb
      fun q x a v w573381 => by rw [w573381 q.1.2]
  exact v282432.congr (he.pull (w840430 Γ C W D)) fun _ _ => Iff.rfl

theorem w294545 (hC : w628217 Γ C) {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) (w654577 : w733139 e)
    (hb : ∀ π x f, R π x f → ∃ f', (∀ w, w668302 ℂ (f' w) ≤ e π) ∧ R π x f')
    (w528665 : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) f, w765830 Γ' (ρ.v539520 C) (fun π => W (ρ.par π)) f →
      v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : v282432 Γ fun π x => ∃ f, R π x f := by
  obtain ⟨n, w482155, hn⟩ := hC.1
  obtain ⟨D, w757562, w348618⟩ : ∃ D : Γ.P → ℕ, w733139 D ∧ ∀ π k, k ≤ e π → k + (n π + 1) ^ 2 ≤ D π :=
    ⟨_, w654577.add ((w482155.add (w733139.const 1)).pow (w733139.const 2)), fun π k hk => Nat.add_le_add_right hk _⟩
  have h1 : v282432 (Γ.v952775 fun π => W π × B) fun π x => ∃ a, w005848 C W D π x.1 a x.2 :=
    v282432.congr (hD.pure fun _ => True) fun π x => iff_true_intro
      ⟨⟨⟨fun w => (C π x.1).v602622 (D π) fun m => x.2 (w, m), fun _ => ⟨_, rfl⟩⟩⟩, fun _ => rfl⟩
  have h2 : v282432 (w027561 Γ C W D) fun π x => R π x.1 x.2.down.1 :=
    w528665 (w027561 Γ C W D) (Hom.w974621 Γ (w889322 C W D) (fun π => W π × B) (w005848 C W D) (w259872 C W D))
      (fun _ x => x.2.down.1) (w552190 hD hT hP hR hC w757562)
  refine v282432.congr (hD.w691976 (Γ := Γ) (Y := w889322 C W D) (W := fun π => W π × B) (r := w005848 C W D)
    (h := w259872 C W D) (R := fun π x a => R π x a.down.1) h1 h2) fun π x =>
    ⟨fun ⟨f, hf⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨f', hf', hr⟩ := hb π x f hf
  exact ⟨⟨⟨f', fun w => (hR _ _ (hn π x)).2 _ _ (w348618 π _ (hf' w))⟩⟩, hr⟩

end
end w083522
end w439130.w618655

