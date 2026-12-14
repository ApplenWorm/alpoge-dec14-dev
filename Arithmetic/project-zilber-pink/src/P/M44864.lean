import P.M77392
import P.M02019

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.w624951.w544874
open MvPolynomial w693945 w399838.K
variable {ι 𝓕 : Type} [Fintype ι] [DecidableEq ι] {R N j : ℕ}
theorem w644784 {β : Type} [v405338 ℂ β] (B : w524132 R) (c : v811181 ℂ β ≤ R) {S : β → Prop} (h : w671894 R fun x : Unit × β => S x.2) {x} (hx : S x) :
    ∃ x, S x ∧ w436018 ℂ (A 1 (A 2 R)) x :=
  have c0 : ∀ x, v811181 ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  (v783589.w180934 _ _ _ B (c0 _) c _ h () () x hx).1.imp fun _ k => ⟨k.1, v783589.w761550.1 _ _ _ (w641148 B) (c0 _) (v381367 c) _ _ nofun k.2⟩
def w886607 (Z : (ι → ℂ) → Prop) (p₀ : ι → ℂ) (φ : 𝓕 → ι → MvPolynomial ι ℂ) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := eval p₀ P = 1 ∧ ∀ p, Z p → (∀ f r, ∑ t, eval p (φ f t) * eval p (Q t r) = 0) ∧
  ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0
theorem w419095 {Z : (ι → ℂ) → Prop} {p₀ : ι → ℂ} {φ : 𝓕 → ι → MvPolynomial ι ℂ} {b : Fin (N + 1) → ι} {P : MvPolynomial ι ℂ}
    {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ} (B : w524132 R) (n : Fintype.card ι ≤ R) (n' : N ≤ R) (l : j ≤ R) (h : w671894 R Z) (a : ∀ t, w123946 R (p₀ t))
    (u : ∀ f t, v071449 R (φ f t)) (d : P.totalDegree ≤ j ∧ ∀ t r, totalDegree (Q t r) ≤ j) (s : w886607 Z p₀ φ b P Q) :
    ∃ P Q, (v071449 (A 4 R) P ∧ ∀ t r, v071449 (A 4 R) (Q t r)) ∧ w886607 Z p₀ φ b P Q := by
  have : w219439 (w407511 B) (Fintype.card ι) 0 := ⟨n⟩
  have : w219439 (w407511 B) N 0 := ⟨n'⟩
  have : w219439 (w407511 B) j 0 := ⟨l⟩
  obtain ⟨x, x1, w838305⟩ := w644784 (β := Option (ι × Fin (N + 1)) → w463224 ι j → ℂ) (w641148 B) (w294069 B _)
    (S := fun x => w886607 Z p₀ φ b (w855738 (x none)) fun t r => w855738 (x (some (t, r)))) (by
      have := (w673381.v376620 (s := w407511 B) h).comp
      have : w779472 ℂ (w407511 B) p₀ 0 := ⟨fun t => a t.1⟩
      have := fun f t => v921748.w130823 (s := w407511 B) (u f t)
      unfold w886607
      exact w078961 B) (x := fun o m => (o.elim P fun q => Q q.1 q.2).coeff (w097175 m)) (by
        simpa only [Option.elim, w063568 d.1, fun t r => w063568 (d.2 t r)] using s)
  rw [w400815, w400815] at w838305
  have w603763 : ∀ o, v071449 (A 4 R) (w855738 (x o)) := fun o => w584807 (fun m => w838305 (o, m, ())) (v665522 B (v381367 n) (v381367 l))
  exact ⟨_, _, ⟨w603763 none, fun _ _ => w603763 _⟩, x1⟩
end w399838.w624951.w544874
