import P.M49748
noncomputable section
namespace w439130.w618655.w504458
open MvPolynomial
open scoped Classical

theorem w665507 {P : Type} [v074912 P] {D : P → ℕ} (hD : w733139 D) :
    w733139 fun π => (Finset.range (D π + 1) ×ˢ Finset.range (D π + 1)).card := by
  simp only [Finset.card_product, Finset.card_range]
  exact (hD.add (w733139.const 1)).mul (hD.add (w733139.const 1))

theorem w258960 {P : Type} [v074912 P] {D : P → ℕ} (hD : w733139 D) :
    w133511 fun π => Fin (D π + 1) × Fin (D π + 1) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact (hD.add (w733139.const 1)).mul (hD.add (w733139.const 1))

theorem w149730 (hT : w285275) {Γ : w289150} {D : Γ.P → ℕ} {y a} (hD : w733139 D)
    (hy : w431947 Γ (fun _ => ℕ × ℕ) y) (ha : w431947 Γ (fun _ => Fin 2) a) :
    w537421 Γ fun π x => eval (a π x) (w455305 (D π) (y π x)) := by
  refine w537421.congr (hT.sum (s := fun π => Finset.range (D π + 1) ×ˢ Finset.range (D π + 1))
    (φ := fun π x m => y π x m * a π x 0 ^ m.1 * a π x 1 ^ m.2) (w665507 hD) ?_)
    (fun π x => w934367 _ _ _)
  intro Γ' ρ j hj
  have hj1 : w733139 fun π => (j π).1 := (hD.comp ρ.w050328).v558824 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  have hj2 : w733139 fun π => (j π).2 := (hD.comp ρ.w050328).v558824 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  exact hT.mul (hT.mul (hy.v601682 ρ j) (hT.pow (ha.v601682 ρ fun _ => 0) hj1)) (hT.pow (ha.v601682 ρ fun _ => 1) hj2)

theorem w432351 (hL : w081967) (hT : w285275) {Γ : w289150} {D : Γ.P → ℕ}
    {u : ∀ π, Γ.X π → Fin (D π + 1) × Fin (D π + 1) → ℂ}
    (hu : w431947 Γ (fun π => Fin (D π + 1) × Fin (D π + 1)) u) :
    w431947 Γ (fun _ => ℕ × ℕ) fun π x => ext (D π) (u π x) := by
  apply w431947.intro
  intro Γ' ρ j
  exact hT.ite (hL.pure fun π => (j π).1 ≤ D (ρ.par π) ∧ (j π).2 ≤ D (ρ.par π))
    (hu.v601682 ρ fun π => (⟨(j π).1 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨(j π).2 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) hT.zero

theorem w352153 (hT : w285275) {Γ : w289150} : w431947 Γ (fun _ => Fin 2) fun _ _ _ => 0 :=
  w431947.intro fun _ _ _ => hT.zero

theorem w500033 (hL : w081967) (hT : w285275) {Γ : w289150} {D : Γ.P → ℕ} {y} (hD : w733139 D)
    (hy : w431947 Γ (fun _ => ℕ × ℕ) y) :
    v282432 Γ fun π x => ∃ t : Fin 2 → ℂ, eval t (w455305 (D π) (y π x)) ≠ eval 0 (w455305 (D π) (y π x)) := by
  refine hL.w922488 fun Γ' ρ a ha => ?_
  exact hT.ne (w149730 hT (hD.comp ρ.w050328) (hy.pull ρ) ha) (w149730 hT (hD.comp ρ.w050328) (hy.pull ρ) (w352153 hT))

theorem w930187 (hL : w081967) (hT : w285275) {Γ : w289150} {D : Γ.P → ℕ} {y} (hD : w733139 D)
    (hy : w431947 Γ (fun _ => ℕ × ℕ) y) : v282432 Γ fun π x => (w455305 (D π) (y π x)).totalDegree ≤ D π := by
  refine v282432.congr (hL.w342952 (R := fun π x w => D π < (w.1 : ℕ) + w.2 → y π x ((w.1 : ℕ), (w.2 : ℕ)) = 0)
    (w258960 hD) fun Γ' ρ j => hL.imp
    (hL.pure fun π => D (ρ.par π) < ((j π).1 : ℕ) + (j π).2)
    (hT.eq (hy.v601682 ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ))) hT.zero)) fun π x => ?_
  rw [w508273, Prod.forall]

theorem w434006 (hL : w081967) (hT : w285275) {Γ : w289150} {D : Γ.P → ℕ} {y} (hD : w733139 D)
    (hy : w431947 Γ (fun _ => ℕ × ℕ) y) :
    v282432 Γ fun π x => Irreducible (w455305 (D π) (y π x)) ∧ (w455305 (D π) (y π x)).totalDegree ≤ D π := by
  have hfac : v282432 Γ fun π x => ∃ u v : Fin (D π + 1) × Fin (D π + 1) → ℂ,
      (∃ t, eval t (w455305 (D π) (ext (D π) u)) ≠ eval 0 (w455305 (D π) (ext (D π) u))) ∧
      (∃ t, eval t (w455305 (D π) (ext (D π) v)) ≠ eval 0 (w455305 (D π) (ext (D π) v))) ∧
      ∀ t, eval t (w455305 (D π) (y π x)) = eval t (w455305 (D π) (ext (D π) u)) * eval t (w455305 (D π) (ext (D π) v)) := by
    refine hL.w922488 fun Γ' ρ u hu => ?_
    refine hL.w922488 fun Γ'' ρ' v w573381 => ?_
    have hD' := (hD.comp ρ.w050328).comp ρ'.w050328
    have hu' := w432351 hL hT (hu.pull ρ')
    have hv' := w432351 hL hT w573381
    have hy' := (hy.pull ρ).pull ρ'
    refine hL.and (w500033 hL hT hD' hu') (hL.and (w500033 hL hT hD' hv') ?_)
    refine hL.w416830 fun w583609 w103635 t ht => ?_
    have w431364 := hD'.comp w103635.w050328
    exact hT.eq (w149730 hT w431364 (hy'.pull w103635) ht)
      (hT.mul (w149730 hT w431364 (hu'.pull w103635) ht) (w149730 hT w431364 (hv'.pull w103635) ht))
  refine v282432.congr (hL.and (w930187 hL hT hD hy) (hL.and (w500033 hL hT hD hy) (hL.not hfac)))
    fun π x => ?_
  constructor
  · rintro ⟨hi, hd⟩; exact ⟨hd, (w557590 hd).1 hi⟩
  · rintro ⟨hd, hi⟩; exact ⟨(w557590 hd).2 hi, hd⟩

end w439130.w618655.w504458
