import P.M51939

noncomputable section

namespace w439130.w618655

open w893729.v425721 (w085440 v887172 w955998 top)

namespace w532383

variable {P : Type} [v074912 P] {V : P → Type}

theorem w377362 (al : w983855) {f g : ∀ π (τ : v359570 (V π)), τ.k} (p : P → Prop) [∀ π, Decidable (p π)]
    (hf : w851393 V f) (hg : w851393 V g) : w851393 V fun π τ => if p π then f π τ else g π τ := by
  refine al.cases p ?_ ?_
  · convert al.pull (ρ := fun π : {π // p π} => π.1) hf w733139.id'.val using 2 with π
    exact funext fun τ => if_pos π.2
  · convert al.pull (ρ := fun π : {π // ¬p π} => π.1) hg w733139.id'.val using 2 with π
    exact funext fun τ => if_neg π.2

theorem w428563 (al : w983855) {r : P → ℕ} (M : ∀ π (τ : v359570 (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : v359570 (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : w851393 V fun π τ => M π τ (i π) (j π)) (hp : w851393 V fun π τ => p π τ (i π)) :
    w851393 V fun π τ => (M π τ).updateCol (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateCol_apply]
  exact w377362 al _ hp hM

theorem w830421 (al : w983855) {r : P → ℕ} (M : ∀ π (τ : v359570 (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : v359570 (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : w851393 V fun π τ => M π τ (i π) (j π)) (hp : w851393 V fun π τ => p π τ (j π)) :
    w851393 V fun π τ => (M π τ).updateRow (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateRow_apply]
  exact w377362 al _ hp hM

theorem w868528 (al : w983855) (w097175 : w080159) : w450891 := by
  intro P _ V J r A ω hr w513829 hA hω
  have h1 : v174850 V fun π τ => w085440 τ.v (A π τ) (ω π τ) :=
    (w097175.many (I := fun π => Fin (r π) → J π)
      (f := fun π τ σ => τ.v ((A π τ).submatrix id σ).det * ∏ j, ω π τ (σ j)) ((w133511.fin hr).v078046 w513829)
      fun _ _ ρ hρ σ => w097175.mul
        (w097175.atom (al.det (M := fun π τ => (A (ρ π) τ).submatrix id (σ π)) (hr.comp hρ) fun _ _ ρ' w694965 j =>
          hA _ (fun π => ρ (ρ' π)) (hρ.comp w694965) fun π => ((j π).1, σ (ρ' π) (j π).2)))
        ((w097175.many (f := fun π τ j => ω (ρ π) τ (σ π j)) (w133511.fin (hr.comp hρ)) fun _ _ ρ' w694965 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp w694965) fun π => σ (ρ' π) (j π)).2.2 fun _ => Finset.univ)).1
  have h2 : v174850 V fun π τ => top τ.v (A π τ) (ω π τ) :=
    (w097175.many (I := fun π => Fin (r π) × J π) (f := fun π τ q => τ.v (A π τ q.1 q.2) * ω π τ q.2)
      ((w133511.fin hr).v227210 w513829) fun _ _ ρ hρ q => w097175.mul (w097175.atom (hA _ ρ hρ q)) (hω _ ρ hρ fun π => (q π).2)).1
  refine ⟨h1, w097175.mul (w097175.pow (w097175.max w097175.one h2) hr) (w097175.max w097175.one (w097175.inv h1)), fun p hp => ?_⟩
  simp only [w955998, div_eq_mul_inv]
  exact w097175.mul (w097175.many (I := fun π => (Fin (r π) → J π) × Fin (r π))
      (f := fun π τ x => τ.v (((A π τ).submatrix id x.1).updateCol x.2 (p π τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω π τ (x.1 j)) (((w133511.fin hr).v078046 w513829).v227210 (w133511.fin hr))
      fun _ _ ρ hρ x => w097175.mul
        (w097175.atom (al.det (M := fun π τ => ((A (ρ π) τ).submatrix id (x π).1).updateCol (x π).2 (p (ρ π) τ))
          (hr.comp hρ) fun _ _ ρ' w694965 j => w428563 al
            (fun π τ => (A (ρ (ρ' π)) τ).submatrix id (x (ρ' π)).1) (fun π τ => p (ρ (ρ' π)) τ) _ _ _
            (hA _ (fun π => ρ (ρ' π)) (hρ.comp w694965) fun π => ((j π).1, (x (ρ' π)).1 (j π).2))
            (al.pull hp.2 ((hρ.comp w694965).w734068 fun π => (j π).1))))
        ((w097175.many (f := fun π τ j => ω (ρ π) τ ((x π).1 j)) (w133511.fin (hr.comp hρ)) fun _ _ ρ' w694965 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp w694965) fun π => (x (ρ' π)).1 (j π)).2.2
            fun π => Finset.univ.erase (x π).2)).1 (w097175.inv h1)

theorem w693675 (al : w983855) (w097175 : w080159) : w256873 := fun _ _ _ _ _ _ b ξ j hs hw =>
  w097175.pow (w097175.many (f := fun π τ l => τ.v (τ.φ (ξ π (j π)) - τ.φ (b π l))) (w133511.fin hs) fun _ _ ρ _ l =>
    w097175.atom (al.sub (al.atom fun π => ξ (ρ π) (j (ρ π))) (al.atom fun π => b (ρ π) (l π)))).2.1 hw

end w532383

theorem w207655 : w670420 := fun al w097175 => ⟨w532383.w868528 al w097175, w532383.w693675 al w097175⟩

end w439130.w618655
