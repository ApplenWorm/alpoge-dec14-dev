import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w296891
open KaehlerDifferential

variable {E K : Type} [Field E] [Field K] [Algebra E K]

def w767388 (R : Subring K) (κ : K) (ϑ : Ω[K⁄E]) (g : K) : Prop :=
  ∃ e ∈ R, D E K g = (e * κ) • ϑ

theorem w739556 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g h : K} (hg : g ∈ R) (hh : h ∈ R)
    (hg' : w767388 R κ ϑ g) (hh' : w767388 R κ ϑ h) : w767388 R κ ϑ (g * h) := by
  obtain ⟨e₁, he₁, h₁⟩ := hg'
  obtain ⟨e₂, he₂, h₂⟩ := hh'
  refine ⟨g * e₂ + h * e₁, add_mem (mul_mem hg he₂) (mul_mem hh he₁), ?_⟩
  rw [Derivation.leibniz, h₁, h₂, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem w560699 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g : K} (hg : g⁻¹ ∈ R)
    (hg' : w767388 R κ ϑ g) : w767388 R κ ϑ g⁻¹ := by
  obtain ⟨e, he, h⟩ := hg'
  refine ⟨-(g⁻¹ ^ 2 * e), neg_mem (mul_mem (pow_mem hg 2) he), ?_⟩
  rw [Derivation.leibniz_inv, h, smul_smul]
  congr 1
  ring

theorem w618055 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {S : Set K}
    (hR : (Algebra.adjoin E S : Set K) ⊆ R) (hS : ∀ s ∈ S, w767388 R κ ϑ s) {g : K}
    (hg : g ∈ Algebra.adjoin E S) : w767388 R κ ϑ g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, he₁, h₁⟩ := hx
    obtain ⟨e₂, he₂, h₂⟩ := hy
    exact ⟨e₁ + e₂, add_mem he₁ he₂, by rw [map_add, h₁, h₂, ← add_smul, add_mul]⟩
  | mul x y hx' hy' hx hy => exact w739556 (hR hx') (hR hy') hx hy

end w296891

theorem w296891 : w008038 := by
  intro hG hU hV hR hP hS hF hN Φ E _ _ φ ϑ w370961 z
  have hη : v586620 φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have w217862 : v586620 φ.q ⤳ φ.i z := hη ▸ (genericPoint_specializes z).map φ.i.continuous
  have w584012 : Φ.c (v586620 φ.q) ≠ 0 := (hS Φ (v586620 φ.q)).1
  have hunit : w784698 (v586620 φ.q) (Φ.c (φ.i z) / Φ.c (v586620 φ.q)) := (hS Φ (φ.i z)).2.2.1 _ w217862
  obtain ⟨⟨v, w573381, w961853⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have w534775 : ∀ a b α β, v230335 φ.q a α → v230335 φ.q b β → v230335 φ.q (a * b) (α * β) := by
    intro a b α β ha hb
    obtain ⟨w350689, rfl⟩ := (w573381 _ _).1 ha
    obtain ⟨hb1, rfl⟩ := (w573381 _ _).1 hb
    exact (w573381 _ _).2 ⟨mul_mem w350689 hb1, by rw [← map_mul]; rfl⟩
  set κ := v ⟨_, hunit.2.1⟩ with hκ
  have w336326 : κ ≠ 0 := (w961853 _).2 hunit
  have w613610 : v230335 φ.q (Φ.c (φ.i z) / Φ.c (v586620 φ.q)) κ := (w573381 _ _).2 ⟨_, rfl⟩
  have step : ∀ F e, Φ.v494048 (Φ.c (φ.i z)) F e → e ∈ w285463.w461946 (φ.i z) → ∀ f',
      v230335 φ.q F f' → ∃ e' ∈ w285463.w461946 z, (w784698 z e' ↔ w784698 (φ.i z) e) ∧
        KaehlerDifferential.D E φ.C.field f' = (e' * κ) • ϑ := by
    intro F e w721173 he f' hf'
    obtain ⟨e', w877676, w386693, w043702, -⟩ := (hR φ.C.X Φ.X φ.i).2 z e he
    refine ⟨e', w386693, w043702, w370961.2 F (e * (Φ.c (φ.i z) / Φ.c (v586620 φ.q))) f' (e' * κ) ?_ hf'
      (w534775 _ _ _ _ w877676 w613610)⟩
    unfold w919280.v494048 at w721173 ⊢
    rw [w721173]
    congr 1
    field_simp
  refine ⟨κ, w336326, w613610, ?_, ?_⟩
  · intro f hf
    obtain ⟨χ, w047063⟩ := Φ.w196662 (φ.i z)
    have w069916 : v586620 φ.q ∈ χ.U := w217862.mem_open χ.U.isOpen w047063
    obtain ⟨t, ρ, hres⟩ := ((hF Φ E φ) χ.tow558414).1 w069916
    obtain ⟨-, hW, hadj, -⟩ := ((hF Φ E φ) χ.tow558414).2 t ρ hres
    have w198414 : genericPoint φ.C.X ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := by
      show φ.i (genericPoint φ.C.X) ∈ χ.U
      rw [← hη]
      exact w069916
    have w925840 : z ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := w047063
    have w123472 := hG.sections' E φ.C.X φ.C.hom ((TopologicalSpace.Opens.map φ.i.base).obj χ.U) w198414
    have hsub : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) ⊆ w285463.w461946 z := by
      intro g hg
      rw [hadj] at hg
      exact (w123472.2.1 g).1 hg z w925840
    have hgen : ∀ s ∈ Set.range ρ, w296891.w767388 (w285463.w461946 z) κ ϑ s := by
      rintro _ ⟨a, rfl⟩
      have w298432 := ((hU Φ.X).2.2 χ.U χ.mem a (φ.i z) w047063).1
      obtain ⟨e, he, w721173⟩ := (hS Φ (φ.i z)).2.2.2 _ w298432
      obtain ⟨e', w681963, -, hD⟩ := step _ e w721173 he (ρ a) (hres.2.2 a)
      exact ⟨e', w681963, hD⟩
    obtain ⟨s, w217322, hs0, w585401, w418136⟩ := (w123472.2.2 hW).1 z w925840 f hf
    rw [← hadj] at w217322 w418136
    have hgs := w296891.w618055 hsub hgen w217322
    have w823861 := w296891.w618055 hsub hgen w418136
    have hfe : f = s * f * s⁻¹ := by field_simp
    rw [hfe]
    exact w296891.w739556 (hsub w418136) w585401 w823861 (w296891.w560699 w585401 hgs)
  · obtain ⟨F, hF', e, w721173, w152904⟩ := (hN Φ E φ).1 z
    obtain ⟨f', w153819, w589905, -, -⟩ := (hR φ.C.X Φ.X φ.i).2 z F hF'
    obtain ⟨e', -, w043702, hD⟩ := step F e w721173 w152904.2.1 f' w153819
    exact ⟨f', w589905, e', w043702.2 w152904, hD⟩

end w439130.w285463.v861911
