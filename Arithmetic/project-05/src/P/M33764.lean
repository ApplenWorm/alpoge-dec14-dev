module
public import P.M56140
public import P.M34407
public import P.M94570

@[expose] public section

namespace w387988.w607049.w782690
open MvPolynomial w439130.V.w618655

theorem w431673 {G : ℕ → ℕ} (w864562 : w767388 G) (w912555 : v074912.v047363 G) (E : w198150)
    {ι κ : Type} (W : ι → E.K) (w243223 : E.τ → ι) (hτ : W ∘ w243223 = E.y) (a : κ → E.K) (m : ℕ)
    (hW : ∀ l, w854558 (w618655.w742150 G m) E.y (W l))
    (ha : ∀ j, w854558 (w618655.w742150 G m) E.y (a j))
    (A : MvPolynomial κ ℤ) (hA : v992012 (w618655.w742150 G m) A) (w671926 : aeval a A ≠ 0)
    {F : Type} [Field F] (x : ι → F) (b : κ → F) (hspec : w440010 (Sum.elim W a) (Sum.elim x b))
    (w159613 : ¬ w536890 (G (w618655.w294428 G m)) (x ∘ w243223)) : aeval b A ≠ 0 := by
  intro hb
  have hτ' : Sum.elim W a ∘ (Sum.inl ∘ w243223) = E.y := hτ
  have w887369 : ∀ l, w854558 (w618655.w742150 G m) E.y (Sum.elim W a l) := by
    rintro (l | j)
    exacts [hW l, ha j]
  have w713276 : aeval (Sum.elim W a) (rename Sum.inr A) ≠ 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  obtain ⟨H, w152520, w954584, w878389⟩ := w912555 E (w618655.w742150 G m) (ι ⊕ κ) (Sum.elim W a) (Sum.inl ∘ w243223)
    (rename Sum.inr A) hτ' w887369 (v992012.rename Sum.inr hA) w713276
  have w579418 : aeval (Sum.elim x b) (rename Sum.inr A) = 0 := by
    rwa [aeval_rename, Sum.elim_comp_inr]
  have hle : w618655.w742150 G m ≤ w618655.w294428 G m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have w912953 : G (w618655.w742150 G m) ≤ G (w618655.w294428 G m) := w864562.1 hle
  exact w159613 ⟨H, w152520, w954584.mono w912953, w878389 F (Sum.elim x b) hspec w579418⟩

end w387988.w607049.w782690
