import P.M45289
import P.M79864

set_option autoImplicit false
namespace w675311.E
open MvPolynomial w419881.w688233 w419881.w351627 w341306 w341306.w618655.w935852 w590838

theorem w816277.den (K : w032377) (val : w618655.w348858) (w002935 : w716109) {Γ : w632472} (D : Γ.α → w704127) {k : Γ.α → ℕ} {u : Γ.α → ℂ} (hs : w417231 Γ fun z => (D z).s) (hN : w417231 Γ fun z => (D z).N)
    (hn : w417231 Γ fun z => (D z).n) (ha : w417231 Γ fun z => (D z).a) (hb : w417231 Γ fun z => (D z).b) (hT : w417231 Γ fun z => (D z).T) (hk : w417231 Γ k) (hG : w727035 Γ fun z => (D z).G)
    (hy : w295602 Γ fun z => (D z).y) (hu : w193074 Γ u) : w418122 Γ fun z => u z ≠ 0 ∧ w618655.Val (k z) (D z).y (u z) ∧
      (∃ e' ≤ k z, ∃ γ, w535378 {t | w618655.Val (k z) (D z).y (u z * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧ w390519 {t | w618655.Val (k z) (D z).y (u z * t)} (k z) (D z).G := by
  have J := w616670 K (v873229 K hs)
  have T := w616670 K hT
  have w := w454046 K Γ fun _ => Unit
  have w512847 : w117227 Γ fun z => {t | w618655.Val (k z) (D z).y (u z * t)} :=
    (val _ _ (w864074 K w T) (fun z => k z.1) (fun z => (D z.1).y) (fun z => u z.1 * z.2 ()) (w408590 K w hk) (w119351 K w hy :) (v665522 K (w485854 K w hu) (v514491 K Γ))).1
  obtain ⟨Z, e⟩ : ∃ Z : Γ.α → Set ℂ, ∀ z, {t | w618655.Val (k z) (D z).y (u z * t)} = Z z := ⟨_, fun _ => rfl⟩
  simp only [e] at w512847 ⊢
  have h1 := (val Γ _ T k (fun z => (D z).y) u hk hy hu).1
  have h2 := w106960 K hk (Φ := fun z e' => ∃ γ, w535378 (Z z) (D z).n (D z).a (D z).b (k z) e' (D z).G γ) fun Δ σ m e' he =>
    w002935 Δ _ (w864074 K m J) _ (fun b => (D (σ b)).G) (w408590 K m hN) (w021605 K (fun z => (D z).G) m hG) (fun b => Z (σ b)) _ _ _ _ _ (pS K m w512847 :) (w408590 K m hn) (w408590 K m ha) (w408590 K m hb) (w408590 K m hk) he
  have h3 := w715738 K J hN (fun z => (D z).G) hG (fun z t => v174850 (Z z) (k z) t) fun Δ σ m t ht => v454453 K (Z := fun b => Z (σ b)) (pS K m w512847 :) (w408590 K m hk) ht
  exact (w464246 K (v989661 K hu) (w464246 K h1 (w464246 K h2 h3)) :)

theorem w200394 : w806945 → w484239 → w813794 → w833130 → w716109 → w119500 w864013 := by
  intro f mem _ w281695 w002935 Γ D k hs hN hn hd ha hb he hT hk hG hy hg E _
  have K := f.tow032377
  have h1 := w281695 Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have en := (mem.1 Γ _ (w616670 K hT)).1 (fun z => (D z).y) hy
  have h2 := w465623 K (w616670 K (v873229 K hs)) (Φ := fun z j => w231743 (w536605 (D z).y) (D z).d ((D z).G j)) fun Θ τ m j hj =>
    ((mem.1 Θ _ (w864074 K m (w616670 K hN))).2 (fun b => w536605 (D (τ b)).y) _ _ (pS K m en :) (w076372 K (fun z => (D z).G) m hG hj) (w408590 K m hd)).2.1
  have h3 := w972207 K (Φ := fun z u => u ≠ 0 ∧ w618655.Val (k z) (D z).y u ∧ (∃ e' ≤ k z, ∃ γ, w535378 {t | w618655.Val (k z) (D z).y (u * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧
    w390519 {t | w618655.Val (k z) (D z).y (u * t)} (k z) (D z).G) fun Δ σ m u hu => w816277.den K f.w377076 w002935 (fun b => D (σ b)) (w408590 K m hs :) (w408590 K m hN :) (w408590 K m hn :) (w408590 K m ha :) (w408590 K m hb :)
      (w408590 K m hT :) (w408590 K m hk) (w021605 K (fun z => (D z).G) m hG) (w119351 K m hy :) hu
  exact (v825352 K h1 (v825352 K h2 h3) :)
end w675311.E
