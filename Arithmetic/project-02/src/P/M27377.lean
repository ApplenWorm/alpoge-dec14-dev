import P.M19524

noncomputable section

namespace w439130.w618655

open w893729 w893729.v999155 w893729.w135607.v193216 w532383
open w893729.v425721 (w085440)

namespace w572450

variable {P : Type} [v074912 P] {V : P → Type} (al : w983855) (w097175 : w080159) (mm : w450891) (w965897 : w256873)
  {g r s M : P → ℕ}

theorem w411035 (hg : w733139 g) (w : ℕ) : w733139 fun π => dim (g π) w := (w733139.const _).mul hg.v121055

theorem w784489 (hr : w733139 r) (hM : w733139 M) : w133511 fun π => w415338 (r π) (M π) :=
  ((w133511.fin hr).v078046 (w133511.fin hM)).v227210 (w133511.fin hr)

include al

theorem w769425 (hr : w733139 r) (A A' : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (x : ∀ π, w415338 (r π) (M π))
    (j : ∀ π, Fin (M π)) : w851393 V fun π τ => v054026 ((A π).map τ.φ) ((A' π).map τ.φ) (x π) (j π) :=
  al.det (M := fun π τ => (((A π).map τ.φ).submatrix id (x π).1).updateCol (x π).2 fun l => (A' π).map τ.φ l (j π))
    hr fun _ _ ρ _ i => w428563 al (fun π τ => ((A (ρ π)).map τ.φ).submatrix id (x (ρ π)).1)
      (fun π τ l => (A' (ρ π)).map τ.φ l (j (ρ π))) _ _ _
      (al.atom fun π => A (ρ π) (i π).1 ((x (ρ π)).1 (i π).2)) (al.atom fun π => A' (ρ π) (i π).1 (j (ρ π)))

theorem w577103 (hg : w733139 g) (z : ∀ π, w189047 (V π) (g π) (s π) (M π)) (t : ∀ π, w279396 (g π) (M π))
    (j : ∀ π, Fin (M π)) : w851393 V fun π τ => ((z π).map τ.φ).row (t π) (j π) :=
  have h := w411035 hg
  al.mul (al.sub
    (al.mul (w769425 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).1) j)
      (w769425 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).2.1) j))
    (al.mul (w769425 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).2.1) j)
      (w769425 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).1) j)))
    (w769425 al (h 17) (fun π => (z π).C) (fun π => (z π).C) (fun π => (t π).2.2) j)

include w097175 w965897

theorem w276832 (hr : w733139 r) (hs : w733139 s) (hM : w733139 M) (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π))
    (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) (w : ℕ) (x : ∀ π, w415338 (r π) (M π)) :
    v174850 V fun π τ => v482476 τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w) (x π) :=
  w097175.inv (w097175.many (f := fun π τ j => τ.v (v054026 ((A π).map τ.φ) ((A π).map τ.φ) (x π) j) *
    wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w j) (w133511.fin hM) fun _ _ ρ hρ j => w097175.mul
      (w097175.atom (w769425 al (hr.comp hρ) (fun π => A (ρ π)) (fun π => A (ρ π)) (fun π => x (ρ π)) j))
      (w965897 _ _ _ _ (fun _ => w) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (.const w))).1

theorem w865853 (hg : w733139 g) (hs : w733139 s) (hM : w733139 M) (z : ∀ π, w189047 (V π) (g π) (s π) (M π))
    (t : ∀ π, w279396 (g π) (M π)) : v174850 V fun π τ => ((z π).map τ.φ).w021575 τ.v (t π) :=
  have h := w411035 hg
  w097175.mul (w097175.mul
    (w276832 al w097175 w965897 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).1)
    (w276832 al w097175 w965897 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).2.1))
    (w276832 al w097175 w965897 (h 17) hs hM (fun π => (z π).C) (fun π => (z π).b) (fun π => (z π).ξ) 17 fun π => (t π).2.2)

include mm

omit al w097175 in
theorem w882640 (hr : w733139 r) (hs : w733139 s) (hM : w733139 M) (z : ∀ π, w189047 (V π) (g π) (s π) (M π)) (w : ℕ)
    (A : ∀ π (τ : v359570 (V π)), Matrix (Fin (r π)) (Fin (M π)) τ.k)
    (hA : w551632 (fun π => Fin (r π) × Fin (M π)) fun _ _ ρ j =>
      w851393 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) :
    v174850 V fun π τ => w085440 τ.v (A π τ) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) :=
  (mm P V _ r A (fun π τ => wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) hr (w133511.fin hM) hA fun _ _ ρ hρ j =>
    w965897 _ _ _ _ (fun _ => w) (fun π => (z (ρ π)).b) (fun π => (z (ρ π)).ξ) j (hs.comp hρ) (.const w)).1

theorem w797347 (hg : w733139 g) (hs : w733139 s) (hM : w733139 M) (z : ∀ π, w189047 (V π) (g π) (s π) (M π)) :
    v174850 V fun π τ => ((z π).map τ.φ).w641148 τ.v :=
  have h := w411035 hg
  (w097175.many (I := fun π => Fin (dim (g π) 32) → w279396 (g π) (M π))
    (f := fun π τ a => w085440 τ.v (((z π).map τ.φ).row.submatrix a id) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ 32) *
      ∏ i, ((z π).map τ.φ).w021575 τ.v (a i))
    ((w133511.fin (h 32)).v078046 ((w784489 (h 7) hM).v227210 ((w784489 (h 7) hM).v227210 (w784489 (h 17) hM))))
    fun _ _ ρ hρ a => w097175.mul
      (w882640 mm w965897 ((h 32).comp hρ) (hs.comp hρ) (hM.comp hρ) (fun π => z (ρ π)) 32
        (fun π τ => ((z (ρ π)).map τ.φ).row.submatrix (a π) id) fun _ _ ρ' w694965 j =>
          w577103 al (hg.comp (hρ.comp w694965)) (fun π => z (ρ (ρ' π))) (fun π => a (ρ' π) (j π).1) fun π => (j π).2)
      ((w097175.many (f := fun π τ i => ((z (ρ π)).map τ.φ).w021575 τ.v (a π i)) (w133511.fin ((h 32).comp hρ))
        fun _ _ ρ' w694965 i => w865853 al w097175 w965897 (hg.comp (hρ.comp w694965)) (hs.comp (hρ.comp w694965)) (hM.comp (hρ.comp w694965))
          (fun π => z (ρ (ρ' π))) fun π => a (ρ' π) (i π)).2.2 fun _ => Finset.univ)).1

end w572450

open w572450 in
theorem w159177 : w419465 := fun al w097175 tr mm w965897 _ _ _ _ _ _ z hg hs hM =>
  ⟨tr.neg (tr.log (w882640 mm w965897 hg hs hM z 1 (fun π τ => (z π).V₁.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₁ (j π).1 (j π).2)),
    tr.neg (tr.log (w882640 mm w965897 (w411035 hg 2) hs hM z 2 (fun π τ => (z π).V₂.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₂ (j π).1 (j π).2)),
    tr.max tr.zero (tr.neg (tr.log (w797347 al w097175 mm w965897 hg hs hM z)))⟩

end w439130.w618655
