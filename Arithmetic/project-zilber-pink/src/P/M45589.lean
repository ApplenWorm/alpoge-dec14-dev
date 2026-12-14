import P.M53761
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def w807418 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) : v460876 g R →ₗ[R] v460876 g₀ R where
  toFun A := A.submatrix (Sum.map f f) (Sum.map f f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem w549329 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : v460876 g R) : w807418 f A = (v133105 R f)ᵀ * A * v133105 R f := by
  rw [w049358, w038780]; rfl
theorem w140957 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f) (A : v460876 g₀ R) :
    w807418 f (up f A) = A := (w549329 _ _).trans (w922456 hf A)
theorem w716747 {R : Type} [Field R] (f : Fin g₀ → Fin g) (c : R) (a : v460876 g R) (v : w228282.w772616 g r R) (S : w599178 r R) :
    w807418 (ih r f) (v602622 c a v S) = v602622 c (w807418 f a) ((v133105 R f)ᵀ * v) S := by
  have e : ∀ x, Sum.map (ih r f) (ih r f) (w694113 g₀ r x) = w694113 g r (Sum.map (Sum.map f f) id x) := by
    rintro ((x | x) | x | x) <;> simp [w694113, ih]
  have w : ((v133105 R f)ᵀ * v)ᵀ * J (Fin g₀) R = (vᵀ * J (Fin g) R).submatrix id (Sum.map f f) := by
    rw [← w049358, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, w241379]
  ext x y
  obtain ⟨x, rfl⟩ := (w694113 g₀ r).surjective x
  obtain ⟨y, rfl⟩ := (w694113 g₀ r).surjective y
  change v602622 c a v S _ _ = _
  rw [e, e, v602622, v602622, w001122, w001122, w, w038780]
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
theorem w040847 {R : Type} [Field R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (c : R)
    (a : v460876 g₁ R) (v : w228282.w772616 g₁ r R) (S : w599178 r R) : w807418 (ih r f) (up (ih r h) (v602622 c a v S)) = v602622 c 0 0 S := by
  rw [w865639, w716747, w549329, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w418196 d]
  simp
theorem w782557 (f : Fin g₀ → Fin g) (A : v460876 g ℚ) : w807418 f (w228282.toC A) = w228282.toC (w807418 f A) := rfl
theorem w201199 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : v460876 g ℂ) (v : w228282.w772616 g r ℂ) (S : w599178 r ℂ) :
    (v602622 c a v S).map l = v602622 (l c) (a.map l) (v.map l) (S.map l) := w728194 c a v S l.toAddMonoidHom
theorem w703319 (c : ℚ) (a : v460876 g ℚ) (v : w228282.w772616 g r ℚ) (S : w599178 r ℚ) :
    w228282.toC (v602622 c a v S) = v602622 (c : ℂ) (w292559 ℂ a) (w292559 ℂ v) (w292559 ℂ S) := w728194 c a v S (Rat.castHom ℂ).toAddMonoidHom
theorem w173464 {K : Type} [Field K] [CharZero K] {𝔲 : Sub r} (h : w886607 𝔲) {S : w599178 r K} (x : S ∈ w821985 K 𝔲) : S.IsSymm := by
  induction x using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (h A hA).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem w414560 {K m n : Type} [Field K] {U V : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ V) : w821985 K U ≤ w821985 K V :=
  Submodule.span_mono (Set.image_mono h)
theorem w134549 (a : Fin g₀) (b : Fin g₁) : Fin.castAdd g₁ a ≠ Fin.natAdd g₀ b := fun e => by
  have := congrArg Fin.val e
  have := a.2
  simp at *; omega
theorem w433845 {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (a : Fin g₀) (b : Fin (g₁ + r)) :
    (Fin.castAdd r ∘ f) a ≠ ih r h b := by
  induction b using Fin.addCases
  · simpa [ih] using d _ _
  · simpa [ih] using w134549 _ _

section
variable (E : Ext)
include E
theorem w933283 {𝔲 : Sub r} {A : v460876 (g + r) ℚ} : A ∈ v482476 g 𝔲 ↔ ∃ S ∈ 𝔲, A = v602622 0 0 0 S := (E.w222759.1 g r).2.2.1 𝔲 A
theorem w980790 {𝔲 : Sub r} {Y : v460876 (g + r) ℂ} : Y ∈ w228282.v015092 (v482476 g 𝔲) ↔ ∃ S ∈ w821985 ℂ 𝔲, Y = v602622 0 0 0 S := by
  refine ⟨fun h => ?_, fun ⟨S, x, e⟩ => w971400.2 fun l => (w933283 E).2 ⟨_, w713244.1 x l, by rw [e, w201199]; simp⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨S, s, rfl⟩ := (w933283 E).1 a
    exact ⟨_, w756336 s, by rw [w703319]; simp⟩
  | zero => exact ⟨0, zero_mem _, (w315849 E.w222759.1).symm⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, rfl⟩ := a
    obtain ⟨S', s', rfl⟩ := b
    exact ⟨_, add_mem s s', by simp [w659188 _ _ _ _ _ _ _ _ E.w222759.1]⟩
  | smul c x _ a =>
    obtain ⟨S, s, rfl⟩ := a
    exact ⟨_, Submodule.smul_mem _ c s, by simp [w651891 _ _ _ _ _ E.w222759.1]⟩
theorem shift {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) : T + v394629 g S ∈ w982834 g r ∧
    v918804 (T + v394629 g S) = v918804 T ∧ w340883 (T + v394629 g S) = w340883 T ∧ w833695 (T + v394629 g S) = w833695 T + S ∧
    w779923 (T + v394629 g S) = w779923 T + v602622 0 0 0 ((2 * I) • S) := by
  obtain ⟨m1, -, w894543, w258653, -⟩ := E.w222759
  obtain ⟨-, a, -, b⟩ := (w894543 g r).1 T hT
  obtain ⟨c, d, e, f, -⟩ := (w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) _ (a.add hS)
  rw [b]
  refine ⟨c, d, e, f, ?_⟩
  rw [(w258653 g r _ c).2.2.1, (w258653 g r T hT).2.2.1, w659188 _ _ _ _ _ _ _ _ m1, d, e, f]
  simp only [add_zero, smul_add]
  congr 1
  abel
theorem w809121 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) :
    ∃ X ∈ w982834 g r, w779923 X = w779923 T + v602622 0 0 0 S := by
  obtain ⟨a, -, -, -, b⟩ := shift E hT (hS.smul (2 * I)⁻¹)
  exact ⟨_, a, by rw [b, smul_inv_smul₀ (by simp)]⟩
theorem w651467 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : ∃ v S, S.IsSymm ∧ w779923 T = v602622 I (v708981 (w040329 (v918804 T))) v S ∧
    w779923 T - I • w228282.toC (v599993 g r) = v602622 0 (v708981 (w040329 (v918804 T))) v S := by
  obtain ⟨m1, -, w894543, w258653, -⟩ := E.w222759
  refine ⟨_, _, ?_, (w258653 g r T hT).2.2.1, ?_⟩
  · exact (((w894543 g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)
  · rw [(w258653 g r T hT).2.2.1, v599993, w703319, w651891 _ _ _ _ _ m1, w979114 _ _ _ _ _ _ _ _ m1]
    simp
variable {𝔨 : Lie g} {B : Submodule ℚ (w228282.w772616 g r ℚ)} {L : Sub r} (t : w279396 𝔨 B L)
include t
theorem mk_iff {ε : Bool} {A : v460876 (g + r) ℚ} : A ∈ mk ε 𝔨 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = v602622 c a v S := ((E.w222759.1 g r).2.2.2 ε 𝔨 B L t).1 A
theorem w048193 {A : v460876 (g + r) ℚ} : A ∈ mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = v602622 0 a v S :=
  (mk_iff E t).trans ⟨fun ⟨_, h, x⟩ => h rfl ▸ x, fun x => ⟨0, fun _ => rfl, x⟩⟩
theorem w853302 {T : w300491 (g + r)} (h : w228282.w668408 (mk true 𝔨 B L) T) :
    w779923 T - I • w228282.toC (v599993 g r) ∈ w228282.v015092 (mk false 𝔨 B L) := w971400.2 fun l => by
  obtain ⟨v, S, -, a, b⟩ := w651467 E h.1
  obtain ⟨c, -, a', x, v', y, S', z, e⟩ := (mk_iff E t).1 (w971400.1 h.2.2 l)
  rw [a, w201199, w108492 _ _ _ _ _ _ _ _ E.w222759.1] at e
  rw [b, w201199, e.2.1, e.2.2.1, e.2.2.2, map_zero]
  exact (w048193 E t).2 ⟨_, x, _, y, _, z, rfl⟩
theorem w440148 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b) :
    w146726 f (w860810 (ih r h) (mk false 𝔨 B L)) := fun n y => by
  obtain ⟨n, w223984, rfl⟩ := (w651348 (w510709 hh)).1 y
  clear y
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (w048193 E t).1 w223984
  have k : w642604 0 (v602622 0 a v S) := by simpa using w020874 0 a v S E.w222759.1 (t.1 a x) (t.2.1 S z)
  have b := ((E.w222759.1 g r).1 ℚ 0 1 0 a 0 v 0 S 0).2.2.2.2 (t.1 a x) w642562.G.w770359
  rw [w138100, mul_sub, sub_mul, k.2, k.p] at b
  refine ⟨w301186 hh k, (w651348 (w510709 hh)).2 ⟨_, (w048193 E t).2 ⟨0, zero_mem _, v, y, _, L.smul_mem 2 z, rfl⟩, ?_⟩,
    by simp [up, ← Matrix.mul_assoc, w418196 (w433845 d)],
    by simp [up, Matrix.mul_assoc, w418196 fun x y => (w433845 d y x).symm]⟩
  rw [w969948 (w689079 hh), w504750 (w689079 hh), ← w759210, add_comm (v385319 g r ℚ * _)]
  simpa [w601501] using congrArg (up (ih r h)) b
theorem w842803 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b)
    {n : v460876 (G + r) ℂ} (y : n ∈ w228282.v015092 (w860810 (ih r h) (mk false 𝔨 B L))) : w807418 (ih r f) n ∈ w228282.v015092 (v482476 g₀ L) :=
  w122610 (w807418 (ih r f)) (w228282.v015092 (v482476 g₀ L)) (fun A x => by
    obtain ⟨n, y, rfl⟩ := (w651348 (w510709 hh)).1 x
    obtain ⟨a, -, v, -, S, z, rfl⟩ := (w048193 E t).1 y
    rw [w782557, w040847 d]
    exact w382815 ((w933283 E).2 ⟨S, z, rfl⟩)) y
omit t in
theorem w070587 {N : ℕ} (t : w632594 N 𝔨 B L) : w591806 (mk false 𝔨 B L).toSubmodule N := fun A x0 => by
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (w048193 E t.1).1 x0
  let φ : (v460876 g ℚ × w228282.w772616 g r ℚ × w599178 r ℚ) →ₗ[ℚ] v460876 (g + r) ℚ := ⟨⟨fun p => v602622 0 p.1 p.2.1 p.2.2, fun p q => by
    simp [w659188 _ _ _ _ _ _ _ _ E.w222759.1]⟩, fun c p => by simp [w651891 _ _ _ _ _ E.w222759.1]⟩
  have key : ∀ (a : v460876 g ℤ) (v : w228282.w772616 g r ℤ) (S : w599178 r ℤ), (∀ i j, |a i j| ≤ N) → (∀ i j, |v i j| ≤ N) →
      (∀ i j, |S i j| ≤ N) → ∃ C : v460876 (g + r) ℤ, (∀ i j, |C i j| ≤ N) ∧ C.map (Int.cast : ℤ → ℚ) =
        v602622 0 (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := fun a v S ha w573381 hS => by
    refine ⟨reindex (w694113 g r) (w694113 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
      (fromBlocks 0 S 0 0)), fun x y => ?_, Matrix.ext fun x y => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (w694113 g r).surjective x
      obtain ⟨y, rfl⟩ := (w694113 g r).surjective y
      simp only [v602622, w001122, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [J, mul_apply, one_apply, ha, w573381, hS]
  have e : v602622 0 a v S = φ (a, 0, 0) + φ (0, v, 0) + φ (0, 0, S) := by rw [← map_add, ← map_add]; simp [φ]
  rw [e]
  refine add_mem (add_mem (w590988 (φ ∘ₗ .inl ℚ _ _) ?_ (t.2.1 x))
    (w590988 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _) ?_ (t.2.2.1 y))) (w590988 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _) ?_ (t.2.2.2 z))
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(w048193 E t.1).2 ⟨_, x, 0, zero_mem _, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key C 0 0 c (by simp) (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(w048193 E t.1).2 ⟨0, zero_mem _, _, x, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key 0 C 0 (by simp) c (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(w048193 E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, _, x, rfl⟩,
      by simpa [φ] using key 0 0 C (by simp) (by simp) c⟩
end

end w228282.w580425
