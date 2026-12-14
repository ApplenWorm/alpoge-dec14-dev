import P.M13139
import P.M59628

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273.J
open w581521 w175273.L w892357 w810138.F Matrix Metric MvPolynomial
open w810138 (w478944 w890648)
open w228282 (v482476 w419489 w145791)
open w228282.N (w368519 w418514 w203803 w011656)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {κ κ' S : Type} (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) (h3 : 3 ∣ M)
include a x₀ w749342 l1 h3
omit w749342 l1 h3
theorem _root_.w740358.w325830 {w568087 : ℕ} (lb : w740358.w084172 w568087) (y₀ : w281848) (w079641 : w968803) (w085643 : w790361) (w054659 : w385744) : w740358.w608910 w568087 := fun am w749342 _ l1 w166225 w097175 w914363 al two ju cn => by
  have key : ∀ g, w056784.w054713 w568087 g fun M => ∀ r 𝔲 (D : w228282.v974137 g r M 𝔲), 3 ∣ M → ∀ (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => w056784.w054713.mono (w056784.w054713.v873474 (w056784.w054713.v873474 (lb.good g) (al g)) (w056784.w054713.v873474 (w056784.w054713.v873474 (w097175 g) (w914363 g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨w097175, w914363⟩, ju⟩ r 𝔲 D h3 B κ _ θ w942810 hb => show (∀ V (ε : ℝ), v556251 (B.X r) (w357546 (w228768 D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (w357546 (w228768 D.θ θ)) (v657442 M 𝔲 p) = k ∧
          w228282.w642562.w775760 𝔲 N s.1 p.1 ∧ w219439 B.E N (B.v687841 p) (B.v687841 s)) → (∀ p ∈ F, ∀ q ∈ F, w478944 (w228768 D.θ θ p) (w228768 D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, v383889 (B.X r) (w228768 D.θ θ) (v657442 M 𝔲) V p) ∧ v347552 (B.X r) (w228768 D.θ θ) (v657442 M 𝔲) (w632472 M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, w583508 PP (min c₀ c₁) (v481252 γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.w176739 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => w228282.N.w506890 c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.w032616 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, w087246, w105579⟩ := w914363 r 𝔲 D h3 B κ θ w942810 hb
    have w504903 := fun S Q => top (S := S) (Q := Q) a x₀ w749342 l1 h3 hg D hb.model.ne M0 (w097175 r 𝔲 D h3 B κ θ w942810 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ w942810 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((w087246 ⊤).1 W).1 h).1) w105579 (ju r 𝔲 D h3 B κ θ w942810 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := w710985 a l1 D.symm x₀ y₀ w749342 two q
      refine (w504903 _ _ (w829085 a x₀ l1 D.symm q y₀ two (a.b.w860498 g r M _ _ hg) hb fun β _ δ ε hε => w529914 a x₀ l1 w079641 c0 hε w085643 w054659 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, w490815, w269817, v6, w623771⟩ := hF p m
      exact (nb _ s hs p (w368519 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, w490815, w269817, Nat.cast_le.2 (Nat.le_floor v6), w623771⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, w813017 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (w504903 _ _ (w850652 a l1 D.symm fun β _ δ ε hε => w936508 c0 hε w085643 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, w490815⟩ := hF p m
    obtain ⟨w617143, w020316, -⟩ := w396265 a l1 D.symm (w368519 hV v) u
    rw [v657442, ← w020316] at w490815
    obtain ⟨γ₀, g1, δ₀, g2, w, w731638, w969539⟩ := w490815.le (w884074 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z w617143).1).1).1)
    obtain ⟨w247127, w187560, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w w731638
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((w749342 g r B).1 γ₀ (w228282.w822929 a.l g1) δ₀ (w912113 x₀.lv _ h3 g2)) ((w749342 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, w823203, w748634⟩ := t' l'
    obtain ⟨w874698, w673434, w105799, -⟩ := t2 w w247127
    rw [← show z = v481252 γ₀ δ₀ w from w969539] at w874698 w673434 w105799
    obtain ⟨-, t8, t9, -⟩ := w748634 z w874698
    refine ⟨l'', t8 (w673434 ((((L _ _).1 v2).2 w).1 w731638)), w813017 (w823203 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (v892529 a x₀ w749342 l1 h3 w079641 w166225 D.symm w874698 (w105799.ge.trans ?_))).trans (w031880 w749342 l1 D.symm i d w617143).2.1.le)⟩
    rintro _ ⟨o, w802905, rfl⟩
    exact w490815.ge ⟨γ₀, g1, δ₀, g2, o, w187560.le w802905, rfl⟩
  exact ⟨fun g => w056784.w054713.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => w056784.w054713.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩
end w175273.J
end
