module
public import P.M68380
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.w056610.w010690
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.w450958

theorem w211533 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, w586498 h hb, hz⟩

theorem w326829 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, heq⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, w713276, heq⟩

theorem w864752 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w211533 h (hP.2.2.1 b),
    fun j => w586498 h (hP.2.2.2 j)⟩

theorem w795045 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : w906782 g P T m k f) : w906782 g' P T m k f :=
  ⟨w864752 h hf.1, hf.2.1.trans h, fun i => w326829 h (hf.2.2 i)⟩

theorem w501049 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : w461013 g P m k f) : w461013 g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => w326829 h (hu l), hfr⟩

theorem w770396 {g : ℕ} {τ K : Type} [Field K] {w : τ → K} {J : K} (w513829 : J ≠ 0) {m N : ℕ}
    {f : Fin N → K} (hf : ∀ i, w913216 g w (f i / J ^ m)) (i j : Fin N) :
    w913216 (2 * g) w (f i / f j) := by
  by_cases h0 : f j = 0
  · refine ⟨0, 1, w231464 _, ?_, by simp, by simp [h0]⟩
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ (2 * g) := by simpa using Nat.one_le_two_pow
    simpa using w191211 (σ := τ) h1
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hf i
  obtain ⟨a', b', ha', hb', w021028, hab'⟩ := hf j
  have w812727 : J ^ m ≠ 0 := pow_ne_zero _ w513829
  have w485610 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero w021028 (div_ne_zero h0 w812727)
  refine ⟨a * b', b * a', ?_, ?_, by simp [w055743, w485610], ?_⟩
  · rw [two_mul]; exact w248387 ha hb'
  · rw [two_mul]; exact w248387 hb ha'
  simp only [map_mul, ← hab, ← hab']
  field_simp

theorem w910676 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  have h3 : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by rw [h2]; nlinarith
  exact h3.trans (hG.2 x)

theorem w501507 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 3 * x ≤ G x := by
  have := w910676 hG x
  nlinarith

theorem v818318 {G G' : ℕ → ℕ} (hL : Lift G G') {g d m g' : ℕ} (hm : m ≤ g)
    (hg' : g' + 1 = 2 * G (2 * g)) :
    G (2 * g) ≤ G' g ∧ G g' ≤ G' g ∧ G (2 * g) ≤ G' (g + d) ∧ G (g' + d) ≤ G' (g + d) ∧
      2 * G (2 * g) * m ≤ G' g ∧ 2 * G (2 * g) * (1 + G (g' + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have mono := hG.1
  have w823203 := w501507 hG
  have up : ∀ k j b, G^[k] b ≤ G^[k + j] b := fun k j b => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans ((w823203 _).trans' (by omega))
  have lift : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    ((up k (99 - k) b).trans_eq (by rw [Nat.add_sub_cancel' hk])).trans (hL.2 b)
  set c := g + d
  set A := G (2 * g)
  have hA2 : 2 * g ≤ A := (w823203 _).trans' (by omega)
  have hgA : 2 * g ≤ G g := (w823203 g).trans' (by omega)
  have w344235 : 2 * c ≤ G c := (w823203 c).trans' (by omega)
  have w874724 : A ≤ G (G g) := mono hgA
  have w598512 : A ≤ G (G c) := mono (by omega)
  have w911434 : g' ≤ 2 * A := by omega
  have e1 : A ≤ G' g := w874724.trans (lift 2 (by norm_num) g)
  have e2 : G g' ≤ G' g := by
    have : g' ≤ G (G (G g)) := by have := w823203 A; have := mono w874724; omega
    exact (mono this).trans (lift 4 (by norm_num) g)
  have w694113 : A ≤ G' c := w598512.trans (lift 2 (by norm_num) c)
  have w520117 : c ≤ G (G c) := by have := w823203 (G c); omega
  have hB : g' + d ≤ G (G (G c)) := by have := w823203 (G (G c)); omega
  have w033666 : G (g' + d) ≤ G' c := (mono hB).trans (lift 4 (by norm_num) c)
  have w574061 : 2 * A * m ≤ G' g := by
    have w934791 : m ≤ A := by omega
    have h1 : 2 * A * m ≤ G A := by have := w910676 hG A; nlinarith
    have h2 : G A ≤ G (G (G g)) := mono w874724
    exact h1.trans (h2.trans (lift 3 (by norm_num) g))
  have w727708 : 2 * A * (1 + G (g' + d)) ≤ G' c := by
    set x := G (G (G (G c)))
    have w434634 : G (g' + d) ≤ x := mono hB
    have hAx : A ≤ x := by have := w823203 (G (G (G c))); have := w823203 (G (G c)); omega
    have h1 : 2 * A * (1 + G (g' + d)) ≤ G x := by have := w910676 hG x; nlinarith
    exact h1.trans (lift 5 (by norm_num) c)
  exact ⟨e1, e2, w694113, w033666, w574061, w727708⟩

end w439130.w056610.w010690
