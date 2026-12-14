import P.M10298
set_option autoImplicit false

noncomputable section
namespace w249175.P.w582447
open Module Matrix

variable {ι T : Type}

theorem w619613 (s : Q ≃+* Q) (e : ℕ) (u u' : ι → Q) :
    v454453 e (w401430 u (s ∘ u')) = fun W => v454453 e u (Prod.fst ∘ W) * s (v454453 e u' (Prod.snd ∘ W)) := by
  funext W
  simp only [v454453, w401430, Function.comp_apply, map_prod, Finset.prod_mul_distrib]

theorem w855113 (x : T → ι → Q) (s : Q ≃+* Q) (e : ℕ) (p : T × T) :
    v454453 e (w351761 x s p) = fun W => v454453 e (x p.1) (Prod.fst ∘ W) * s (v454453 e (x p.2) (Prod.snd ∘ W)) :=
  w619613 s e (x p.1) (x p.2)

def w651116 (ι : Type) : ((Fin 2 → ι) × (Fin 2 → ι)) × ((Fin 2 → ι) × (Fin 2 → ι)) ≃
    (Fin 2 → ι × ι) × (Fin 2 → ι × ι) where
  toFun v := (fun i => (v.1.1 i, v.2.1 i), fun i => (v.1.2 i, v.2.2 i))
  invFun W := ((Prod.fst ∘ W.1, Prod.fst ∘ W.2), (Prod.snd ∘ W.1, Prod.snd ∘ W.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem w845182 [Fintype ι] (s : Q ≃+* Q) (F G : (Fin 2 → ι) × (Fin 2 → ι) → Q) :
    (∑ V, F V) * s (∑ V, G V) = ∑ W : (Fin 2 → ι × ι) × (Fin 2 → ι × ι),
      F (Prod.fst ∘ W.1, Prod.fst ∘ W.2) * s (G (Prod.snd ∘ W.1, Prod.snd ∘ W.2)) := by
  rw [map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (w651116 ι) _ _ (fun _ => rfl)

def w169090 [Fintype ι] (L : w403676 ι) (s : Q ≃+* Q) : w403676 (ι × ι) :=
  Matrix.of fun k W => L (k.1.1, k.2.1) (Prod.fst ∘ W.1, Prod.fst ∘ W.2) *
    s (L (k.1.2, k.2.2) (Prod.snd ∘ W.1, Prod.snd ∘ W.2))

theorem w081227 [Fintype ι] (L : w403676 ι) (s : Q ≃+* Q) (u u' w w' : ι → Q) (k : (ι × ι) × (ι × ι)) :
    v008408 (w169090 L s) (w401430 u (s ∘ u')) (w401430 w (s ∘ w')) k =
      v008408 L u w (k.1.1, k.2.1) * s (v008408 L u' w' (k.1.2, k.2.2)) := by
  simp only [v008408, w619613]
  simp only [Matrix.mulVec, dotProduct, w169090, Matrix.of_apply, w401430]
  rw [w845182]
  refine Fintype.sum_congr _ _ (fun W => ?_)
  simp only [map_mul]
  ring

theorem w598150 [Fintype ι] [AddCommGroup T] (x : T → ι → Q) (L : w403676 ι) (s : Q ≃+* Q)
    (h : v176951 x L) : v176951 (w351761 x s) (w169090 L s) where
  ne p := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (h.ne p.2)
    have h1 := congrFun h0 (i, j)
    simp only [w351761, w401430, Function.comp_apply, Pi.zero_apply] at h1 hi hj
    exact mul_ne_zero hi ((map_ne_zero s).2 hj) h1
  add p q := by
    obtain ⟨c₁, hc₁, e₁⟩ := h.add p.1 q.1
    obtain ⟨c₂, hc₂, e₂⟩ := h.add p.2 q.2
    refine ⟨c₁ * s c₂, mul_ne_zero hc₁ ((map_ne_zero s).2 hc₂), ?_⟩
    funext k
    simp only [w351761]
    rw [w081227, e₁, e₂]
    simp only [Pi.smul_apply, smul_eq_mul, w401430, Function.comp_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, map_mul]
    ring

def w504903 (s : Q ≃+* Q) (f g : T → Q) : T × T → Q := fun z => f z.1 * s (g z.2)

theorem w318431 (s : Q ≃+* Q) (A : Set (T → Q)) {f g : T → Q}
    (hf : f ∈ Submodule.span Q A) (hg : g ∈ Submodule.span Q A) :
    w504903 s f g ∈ Submodule.span Q (Set.image2 (w504903 s) A A) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
    | zero =>
      have e : w504903 s f (0 : T → Q) = 0 := by
        funext z; simp only [w504903, Pi.zero_apply, map_zero, mul_zero]
      rw [e]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ =>
      have e : w504903 s f (g₁ + g₂) = w504903 s f g₁ + w504903 s f g₂ := by
        funext z; simp only [w504903, Pi.add_apply, map_add]; ring
      rw [e]; exact Submodule.add_mem _ h₁ h₂
    | smul c g _ h =>
      have e : w504903 s f (c • g) = s c • w504903 s f g := by
        funext z; simp only [w504903, Pi.smul_apply, smul_eq_mul, map_mul]; ring
      rw [e]; exact Submodule.smul_mem _ _ h
  | zero =>
    have e : w504903 s (0 : T → Q) g = 0 := by
      funext z; simp only [w504903, Pi.zero_apply, zero_mul]
    rw [e]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ =>
    have e : w504903 s (f₁ + f₂) g = w504903 s f₁ g + w504903 s f₂ g := by
      funext z; simp only [w504903, Pi.add_apply]; ring
    rw [e]; exact Submodule.add_mem _ h₁ h₂
  | smul c f _ h =>
    have e : w504903 s (c • f) g = c • w504903 s f g := by
      funext z; simp only [w504903, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ h

theorem w677978 (s : Q ≃+* Q) {A B : Set (T → Q)} (h : Submodule.span Q A = Submodule.span Q B) :
    Submodule.span Q (Set.image2 (w504903 s) A A) = Submodule.span Q (Set.image2 (w504903 s) B B) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨f, hf, g, hg, rfl⟩
  · exact w318431 s B (by rw [← h]; exact Submodule.subset_span hf) (by rw [← h]; exact Submodule.subset_span hg)
  · exact w318431 s A (by rw [h]; exact Submodule.subset_span hf) (by rw [h]; exact Submodule.subset_span hg)

theorem v384154 {I K α γ : Type} (gy : I → γ) (w507285 : K → α) (F : α → α → γ) (p q : I → K)
    (h : ∀ J, gy J = F (w507285 (p J)) (w507285 (q J))) (hs : ∀ k₁ k₂, ∃ J, p J = k₁ ∧ q J = k₂) :
    Set.range gy = Set.image2 F (Set.range w507285) (Set.range w507285) := by
  ext y; constructor
  · rintro ⟨J, rfl⟩; exact ⟨_, ⟨p J, rfl⟩, _, ⟨q J, rfl⟩, (h J).symm⟩
  · rintro ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩
    obtain ⟨J, h₁, h₂⟩ := hs k₁ k₂
    exact ⟨J, by rw [h, h₁, h₂]⟩

theorem w891932 [AddCommGroup T] (x : T → ι → Q) (s : Q ≃+* Q) (C : ℕ) (h : w379601 x C) :
    w379601 (w351761 x s) C := by
  intro ν a b hb
  obtain ⟨c, hc, w477261⟩ := h ν a b hb
  refine ⟨fun z => c z.1 * s (c z.2), fun z => mul_ne_zero (hc _) ((map_ne_zero s).2 (hc _)), ?_⟩
  have e1 : Set.range (fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (w351761 x s) (2 ^ ν) a b z J) =
      Set.image2 (w504903 s) (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J)
        (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J) := by
    refine v384154 _ _ _ (fun J => (Prod.fst ∘ J.1, Prod.fst ∘ J.2)) (fun J => (Prod.snd ∘ J.1, Prod.snd ∘ J.2))
      (fun J => ?_) (fun k₁ k₂ => ⟨(fun i => (k₁.1 i, k₂.1 i), fun i => (k₁.2 i, k₂.2 i)), rfl, rfl⟩)
    funext z
    simp only [w504903, row, w855113]
    simp only [w401430, Prod.smul_fst, Prod.smul_snd, map_mul]
    ring
  have e2 : Set.range (fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) => v454453 (a * 4 ^ ν + b) (w351761 x s z) w) =
      Set.image2 (w504903 s) (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => v454453 (a * 4 ^ ν + b) (x z) w)
        (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => v454453 (a * 4 ^ ν + b) (x z) w) := by
    refine v384154 _ _ _ (fun w => Prod.fst ∘ w) (fun w => Prod.snd ∘ w)
      (fun w => ?_) (fun k₁ k₂ => ⟨fun i => (k₁ i, k₂ i), rfl, rfl⟩)
    funext z
    simp only [w504903, w855113]
  show Submodule.span Q (Set.range fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (w351761 x s) (2 ^ ν) a b z J) =
      Submodule.span Q (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) =>
        v454453 (a * 4 ^ ν + b) (w351761 x s z) w)
  rw [e1, e2]
  exact w677978 s w477261

end w249175.P.w582447

theorem w249175.P.w401430 : w249175.w357598 := by
  intro ι T _ _ x L s hc
  exact ⟨⟨_, w249175.P.w582447.w598150 x L s hc⟩, fun C h => w249175.P.w582447.w891932 x s C h⟩
