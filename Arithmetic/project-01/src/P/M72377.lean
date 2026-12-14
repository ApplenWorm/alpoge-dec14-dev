import P.M06476
import P.M74613
import P.M75231
import P.M39144

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432
variable {p : Fin 6 → ℂ × ℂ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {σ τ : RingAut ℂ}

theorem w141057 (e : w340002 →+* ℂ) (g : RingAut w340002) : ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact w944604 e g

theorem w610023 : Countable w340002 := Set.countable_univ_iff.1 ((Algebraic.countable ℚ w340002).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem w973555 {ι : Type} [Countable ι] (S₀ : Finset w340002) (C : ι → Set (v419327 M))
    (h₁ : ∀ g : v419327 M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : v419327 M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset w340002, ∀ g' : v419327 M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : v419327 M) (S : Finset w340002), (∀ z ∈ S₀, g₀.1 z = z) ∧ ∀ g : v419327 M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := w610023
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × w340002)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : v419327 M // ∀ z ∈ S₀, g.1 z = z} × Finset w340002),
      ∃ y : {g : v419327 M // ∀ z ∈ S₀, g.1 z = z} × Finset w340002, x.2 ⊆ y.2 ∧ (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : v419327 M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, w731638⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 w731638
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 w207706 w816711 using st
  let x : ℕ → {g : v419327 M // ∀ z ∈ S₀, g.1 z = z} × Finset w340002 :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (w207706 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : w340002 => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have w881442 : ∀ a b c, ∃ g : RingAut w340002, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : w340002 →+* w340002 := ⟨⟨⟨G, (w881442 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (w881442 a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (w881442 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (w881442 a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : v419327 M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have w586492 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g w586492
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine w816711 n (x n) g w586492 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end w239205.T
