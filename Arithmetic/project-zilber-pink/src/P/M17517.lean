import P.M60058
import P.M86209

set_option autoImplicit false
noncomputable section
namespace w175273.T
open w581521 w581521.w234091 w581521.w234091.w544874 w892357
open w810138 (w478944)
open w810138.F (v556251 w357546)
open w228282 (w228578 co v482476)

theorem w929155 {κ : Type} (v : κ → ℂ) : w478944 v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem w485342 (a : w481439) (x : w037870) {g r M : ℕ} {𝔲 : w228282.Sub r} {B : w892357 g} {B₂ : w892357 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n}
    (w855738 : w028215 e) (w894543 : 3 ∣ M) {𝒮 w061222} (w841755 : w228282.w521616 g r M 𝒮) (w355964 : w228282.w521616 (g + g) (r + r) M w061222) (𝒟 : w228282.v974137 g r M 𝔲)
    (w002542 : w228282.v974137 (g + g) (r + r) M (w780697 𝔲)) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : w295602 B.D.n ℝ → κ → ℂ} {Θ : w295602 B₂.D.n ℝ → κ₂ → ℂ}
    {𝒯 w111452} (b : B.D.Base M θ 𝒯) (b₂ : B₂.D.Base M Θ w111452) (W) :
    v556251 (B.X r ×ˢ B.X r) (w357546 fun p => w504903 (w892357.w228768 𝒟.θ θ p.1) (w892357.w228768 𝒟.θ θ p.2)) W ↔
      v556251 (B.X r ×ˢ B.X r) (w357546 fun p => w892357.w228768 w002542.θ Θ (w403562 e p.1 p.2)) W := by
  obtain ⟨π₁, π₂, hπ, w592866⟩ := (a.b.hB1 g r).2 g r M
  have n0 : ∀ T ∈ w228282.w982834 g r, 𝒟.θ T ≠ 0 := 𝒟.model.ne
  have sp : ∀ T ∈ w228282.w982834 g r, ∀ Z ∈ w228282.v460018 (v482476 g 𝔲) T, w478944 (𝒟.θ T) (𝒟.θ Z) := fun T t Z u => (𝒟.sep T t Z u.1).2 (w228282.w884074 _ u)
  have w893969 : ∀ T ∈ w228282.w982834 _ _, ∀ Z ∈ w228282.v460018 (v482476 (g + g) (w780697 𝔲)) T, w478944 (w002542.θ T) (w002542.θ Z) := fun T t Z u =>
    (w002542.sep T t Z u.1).2 (w228282.w884074 _ u)
  have n1 := fun p (h : p ∈ B.X r ×ˢ B.X r) => w228282.C.w875545 w841755 h.1.1
  have w570428 := fun p (h : p ∈ B.X r ×ˢ B.X r) => w228282.C.w875545 w841755 h.2.1
  have w074350 := fun p (h : p ∈ B.X r ×ˢ B.X r) => w016688 (b.model.ne _ h.1.2) (b.model.ne _ h.2.2)
  have w874362 := fun p (h : p ∈ B.X r ×ˢ B.X r) => (w645524 w855738).2 h
  have w809400 : ∀ p ∈ B.X r ×ˢ B.X r, co M (w228578 p.1.1 p.2.1) ≠ 0 := fun p h => w228282.C.w875545 (T := w228578 p.1.1 p.2.1) w355964 (w874362 p h).1
  have w888237 : ∀ p ∈ B.X r ×ˢ B.X r, Θ (w426023 e p.1.2 p.2.2) ≠ 0 := fun p h => b₂.model.ne _ (w874362 p h).2
  have w456038 := fun p h => And.intro (n1 p h) (w016688 (n0 _ h.2.1) (w074350 p h))
  have w475049 := fun p h => And.intro (w570428 p h) (w016688 (n1 p h) (w074350 p h))
  have w303567 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.2 (And.intro h.2.2 (w016688 (n1 p h) (w570428 p h)))
  have w824431 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.1 (w016688 (w570428 p h) (w074350 p h))
  have w353047 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.2.1 (w016688 (n0 _ h.1.1) (w074350 p h))
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c1 := w885962 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => w504903 (𝒟.θ p.2.1) (w504903 (θ p.1.2) (θ p.2.2))) w456038
      (w003400 c (fun s => (s.1.1, s.2.1, s.1.2, s.2.2)) fun p i => by simp only [w504903, w892357.w228768]; ring)
    have c2 := w885962 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => w504903 (co M p.1.1) (w504903 (θ p.1.2) (θ p.2.2))) w475049
      (w003400 c1 (fun s => (s.2.1, s.1, s.2.2)) fun p i => by simp only [w504903]; ring)
    have w915672 := w157556 x w855738 w894543 b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => w504903 (co M p.1.1) (co M p.2.1)) w303567
      (w003400 c2 (fun s => (s.2.2, s.2.1, s.1)) fun p i => by simp only [w504903]; ring)
    refine v467982 a.l a.b.hB1 w002542 (fun p : B.P r × B.P r => w228578 p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (w426023 e p.1.2 p.2.2)) (fun p h => ⟨(w874362 p h).1, w888237 p h⟩)
      (fun p h T t => ?_) (w451419 (φ := fun p : B.P r × B.P r => w504903 (co M p.1.1) (co M p.2.1))
        (w003400 w915672 Prod.swap fun p i => mul_comm _ _)
        fun p h => ⟨w809400 p h, w888237 p h, ?_⟩)
    · have m := (w844588.1 c).1 h
      obtain ⟨Z, u, Z', u', rfl⟩ := (w584336 a.l 𝒟.symm m.1.1 m.2.1).1 t
      have := w390009 (w390009 (sp _ m.1.1 _ u) (w929155 (θ p.1.2))) (w390009 (sp _ m.2.1 _ u') (w929155 (θ p.2.2)))
      exact ⟨((Z, p.1.2), (Z', p.2.2)), w576349 c h ⟨⟨u.1, m.1.2⟩, u'.1, m.2.2⟩ this, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (w841755.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (w841755.off _ h.2.1).2 none
      refine ⟨1 + 1, fun q => co M q.1.1 (none, u) * co M q.2.1 (none, u'), mul_ne_zero hu hu', fun k => ?_⟩
      obtain ⟨i, w674330, w399631⟩ := w592866 k.1 (none, u') (.inr rfl)
      obtain ⟨j, w630743, w367541⟩ := w592866 (none, u) k.2 (.inl rfl)
      exact ⟨MvPolynomial.X i * MvPolynomial.X j, (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), fun q w => by
        simp only [map_mul, MvPolynomial.eval_X, hπ _ w.1.1 _ w.2.1, w674330, w399631, w630743, w367541, w504903]; ring⟩
  · have s := (w844588.1 c).1
    have st : ∀ p ∈ W, ∀ Z ∈ w228282.v460018 (v482476 g 𝔲) p.1.1, ∀ Z' ∈ w228282.v460018 (v482476 g 𝔲) p.2.1, ((Z, p.1.2), (Z', p.2.2)) ∈ W := fun p h Z u Z' u' =>
      have t := (w584336 a.l 𝒟.symm (s h).1.1 (s h).2.1).2 ⟨Z, u, Z', u', rfl⟩
      have q := w390009 (w893969 (w228578 p.1.1 p.2.1) (w874362 p (s h)).1 _ t) (w929155 (Θ (v780494 e p.1.2 p.2.2)))
      w576349 c h ⟨⟨u.1, (s h).1.2⟩, u'.1, (s h).2.2⟩ q
    have c1 := w885962 w002542 (fun p : B.P r × B.P r => w228578 p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (w426023 e p.1.2 p.2.2)) (fun p h => ⟨w809400 p h, w888237 p h⟩) c
    have c2 := w736605 x w855738 w894543 b b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => w504903 (co M p.1.1) (co M p.2.1)) w303567
      (w876644 c1 id (fun i => (i.2, π₁ i.1, π₂ i.1)) s fun p h => ⟨h, fun i => by
        simp only [w504903, id, hπ _ h.1.1 _ h.2.1]; ring, Iff.rfl⟩)
    have w915672 := v467982 a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => w504903 (co M p.2.1) (w504903 (θ p.1.2) (θ p.2.2))) w824431
      (fun p h T t => ⟨_, st p h T t _ (w228282.w529582 _ (s h).2.1), rfl, rfl⟩)
      (w003400 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [w504903]; ring)
    have w905775 := v467982 a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => w504903 (𝒟.θ p.1.1) (w504903 (θ p.1.2) (θ p.2.2))) w353047
      (fun p h T t => ⟨_, st p h _ (w228282.w529582 _ (s h).1.1) T t, rfl, rfl⟩)
      (w003400 w915672 (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [w504903]; ring)
    exact w003400 w905775 (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [w504903, w892357.w228768]; ring
end w175273.T
