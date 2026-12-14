import P.M25784
noncomputable section
namespace w439130.w618655
namespace w083522
open MvPolynomial w902588
open scoped Classical

abbrev w283858 (Γ : w289150) : w289150 := Γ.v284890.v952775 fun _ => B

def w109499 (Γ : w289150) : Hom (w283858 Γ) Γ := (Hom.w642841 Γ.v284890 _).trans (Hom.v509348 Γ)

abbrev w562116 (Γ : w289150) : w289150 := (w283858 Γ).v952775 fun _ => Bool × B

def w215654 (Γ : w289150) : Hom (w562116 Γ) Γ := (Hom.w642841 (w283858 Γ) _).trans (w109499 Γ)

theorem w741740 (y : ℕ × ℕ → ℂ) : w455305 0 y = MvPolynomial.C (y (0, 0)) := by simp [w455305]

theorem w457113 {K : Type} [Field K] {a b c d t : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = t ↔ (a * d + c * b) / (b * d) = t := by
  rw [div_add_div _ _ hb hd, mul_comm b c]

theorem w344566 (hR : v208099) (hP : w975403) {C0 : w523303} {n : ℕ} (hn : C0.w943908 n) {f g : C0.K} {D : ℕ}
    (hf : w668302 ℂ f + (n + 1) ^ 2 ≤ D) (hg : w668302 ℂ g + (n + 1) ^ 2 ≤ D) :
    ∃ v : Bool × B → ℂ, f = C0.v602622 D (fun w => v (true, w)) ∧ g = C0.v602622 D (fun w => v (false, w)) ∧
      aeval C0.z (w455305 D fun m => v (true, false, m)) ≠ 0 ∧ aeval C0.z (w455305 D fun m => v (false, false, m)) ≠ 0 := by
  obtain ⟨v1, e1, w617143⟩ := w860808 hR hP _ _ hn _ _ hf
  obtain ⟨v2, e2, w020316⟩ := w860808 hR hP _ _ hn _ _ hg
  exact ⟨fun q => cond q.1 (v1 q.2) (v2 q.2), e1, e2, w617143, w020316⟩

def w626790 (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem w512133 (C0 : w523303) (i : Fin 2) :
    C0.v602622 1 (fun q => if q = (true, w626790 i) ∨ q = (false, 0, 0) then 1 else 0) = C0.z i := by
  fin_cases i <;> simp [w523303.v602622, w455305, Finset.sum_product, Finset.sum_range_succ, w626790]

section
variable (hD : w081967) (hT : w285275) (w513159 : w300994) (hP : w975403) (hR : v208099)
variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
include hD hT hP hR

theorem w357218 (hC : w628217 Γ C) {D : Γ.P → ℕ} (w757562 : w733139 D) {y : ∀ π, Γ.X π → B → ℂ} (hy : w431947 Γ (fun _ => B) y) :
    w490344 Γ C fun π x => (C π x).v602622 (D π) (y π x) := by
  obtain ⟨n, w482155, hn⟩ := hC.1
  exact ⟨⟨fun π => 4 * D π * n π, ((w733139.const 4).mul w757562).mul w482155, fun π x => (hR _ _ (hn π x)).1 _ _⟩,
    w798939 hD hT hP (hC.pull (w109499 Γ)) (w757562.comp (w109499 Γ).w050328) (w733139.snd w733139.id') (w431947.pull hy (w109499 Γ))
      (hD.var _)⟩

theorem w483221 (hC : w628217 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) (hψ : w490344 Γ C ψ) :
    ∃ D : Γ.P → ℕ, w733139 D ∧ (∀ π x, w668302 ℂ (φ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π) ∧
      ∀ π x, w668302 ℂ (ψ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π := by
  obtain ⟨w482155, -⟩ := hC.1.choose_spec
  obtain ⟨e, w654577, he⟩ := hφ.1
  obtain ⟨e', w297476, w681963⟩ := hψ.1
  exact ⟨_, (w654577.add w297476).add ((w482155.add (w733139.const 1)).pow (w733139.const 2)),
    fun π x => Nat.add_le_add_right (Nat.le_add_right_of_le (he π x)) _,
    fun π x => Nat.add_le_add_right ((w681963 π x).trans (Nat.le_add_left _ _)) _⟩

theorem w676236 (hC : w628217 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) (hψ : w490344 Γ C ψ) :
    v282432 Γ fun π x => φ π x = ψ π x := by
  obtain ⟨D, w757562, w162464, -⟩ := w483221 hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  have w037780 := w757562.comp (Hom.w642841 Γ fun _ => B).w050328
  refine v282432.congr (w068959 hD (R := fun π x v => φ π x = (C π x).v602622 (D π) v ∧ ψ π x = (C π x).v602622 (D π) v)
    (hD.and (w965288 hD (hφ.pull (Hom.w642841 Γ _)) w037780 (hD.var _))
      (w965288 hD (hψ.pull (Hom.w642841 Γ _)) w037780 (hD.var _)))) fun π x => ⟨fun h => ?_, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  obtain ⟨v, w573381⟩ := (hR _ _ (hn π x)).2 _ _ (w162464 π x)
  exact ⟨v, w573381, h ▸ w573381⟩

theorem w066823 (hC : w628217 Γ C) {a : ∀ π, Γ.X π → ℂ} (ha : w537421 Γ a) :
    w490344 Γ C fun π x => algebraMap ℂ _ (a π x) := by
  have hy : w431947 Γ (fun _ => B) fun π x q => if q = (true, 0, 0) then a π x else if q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.v498322 fun _ => B) fun p => p.2 = (true, 0, 0)) (w537421.pull ha (Hom.v866576 Γ _))
      (hT.ite (hD.pure (Γ := Γ.v498322 fun _ => B) fun p => p.2 = (false, 0, 0)) hT.one hT.zero)
  exact w490344.congr (w357218 hD hT hP hR hC (w733139.const 0) hy) fun π x => by simp [w523303.v602622, w741740]

theorem w204709 (hC : w628217 Γ C) (j : Γ.P → Fin 2) : w490344 Γ C fun π x => (C π x).z (j π) := by
  have hy : w431947 Γ (fun _ => B) fun π _ q => if q = (true, w626790 (j π)) ∨ q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.v498322 fun _ => B) fun p => p.2 = (true, w626790 (j p.1)) ∨ p.2 = (false, 0, 0)) hT.one hT.zero
  exact w490344.congr (w357218 hD hT hP hR hC (w733139.const 1) hy) fun π x => (w512133 (C π x) (j π)).symm

end
end w083522
end w439130.w618655

