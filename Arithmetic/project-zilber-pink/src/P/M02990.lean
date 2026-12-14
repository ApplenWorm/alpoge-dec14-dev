import P.M39023

set_option autoImplicit false
noncomputable section
namespace w056784.S
open w810138.F w299695 w299695.v715206 w299695.w350316 w299695.w747705 MvPolynomial IntermediateField
open w810138 (w478944)

theorem w446853 (f : w409063) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {w060384 : Set A → Prop}
    {sp : A → Set A} {w632472 : Set A → ℕ → Prop} {ζ : ℂ} (hM : v827334 X θ 𝒯) (hS : Spec X θ w060384 sp w632472 ζ) (hζ : ζ ∈ w340002)
    {S : Set A} (h : w060384 S) {w n : ℕ} (hw : dim X (w357546 θ) S = w)
    (hn : ∀ (c₀ : κ) (j : Fin w → κ) (s : Fin w → ℂ),
      (v343061 θ c₀ '' {τ ∈ S | θ τ c₀ ≠ 0 ∧ v343061 θ c₀ τ ∘ j = s}).Countable → ∀ Q : Finset A,
      (∀ p ∈ Q, p ∈ S ∧ θ p c₀ ≠ 0 ∧ v343061 θ c₀ p ∘ j = s) → (∀ p ∈ Q, ∀ q ∈ Q, w478944 (θ p) (θ q) → p = q) → Q.card ≤ n)
    (c : Fin (w + 2) → κ) : ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ w042895 w340002 ((w + 1) * n + 1) P ∧
      ∀ τ ∈ S, eval (θ τ ∘ c) P = 0 := by
  classical
  have hac : IsAlgClosed w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : Countable w340002 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hN := f.w398042 A X (w357546 θ) (f.w602140 A κ X θ 𝒯 hM).1
  obtain ⟨w743629, w309973⟩ := hS.sub S h
  have cl := ((f.w177008 A κ X θ).1 S w743629.1).2.1 _ w309973
  have sub : S ⊆ X := by obtain ⟨T, -, e⟩ := cl; rw [e]; exact Set.sep_subset _ _
  have w222901 : ∀ τ ∈ S, v807956 X θ w340002 τ ⊆ S := fun τ hτ y hy => by
    obtain ⟨T, hT, e⟩ := cl
    rw [e] at hτ ⊢
    exact ⟨hy.1, fun u hu => hy.2 u (hT hu) (hτ.2 u hu)⟩
  have p2 := fun τ hτ => ((f.w508321 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 w340002 hac τ (sub hτ)).2
  obtain ⟨p, hp, hl⟩ := (f.w508321 A κ X θ 𝒯 hM).1 S w340002 w743629 (Set.countable_coe_iff.1 hK)
  have alg : ∀ c₀ (j : Fin w → κ) s, AlgebraicIndependent w340002 s → ∀ τ ∈ S, θ τ c₀ ≠ 0 → v343061 θ c₀ τ ∘ j = s → ∀ a,
      v343061 θ c₀ τ a ∈ algebraicClosure (w056248 w340002 1 s) ℂ := fun c₀ j s hs τ hτ hc e a => by
    refine w324134 (K := w340002) s
      (fun k hk => isAlgebraic_algebraMap (⟨k, w441582 s hk⟩ : w056248 w340002 1 s)) (w582052 _) hs _ fun hi => ?_
    have h1 := ((p2 τ hτ c₀ hc).2 _).2 ⟨Fin.cons a j, by rw [Fin.comp_cons, e]; exact hi⟩
    have h2 := hN.2.2.2.1 _ _ (w222901 τ hτ)
    omega
  have deg : ∀ c₀ (j : Fin w → κ), θ p c₀ ≠ 0 → AlgebraicIndependent w340002 (v343061 θ c₀ p ∘ j) →
      w047238 (w056248 w340002 1 (v343061 θ c₀ p ∘ j)) n (θ p) := fun c₀ j hc hs => by
    have hE := w482413 (K := w340002) (ζ := 1) (v343061 θ c₀ p ∘ j)
    obtain ⟨d, σ, s1, -, ⟨L, a1, a2, a3⟩, s2⟩ := (f.w948529 _ hE).2.2 κ (θ p) (hM.ne p (sub hp)) fun c₁ a => by
      rw [← v286093.w378327 hc]
      exact mem_algebraicClosure_iff.1 (div_mem (alg c₀ j _ hs p hp hc rfl a) (alg c₀ j _ hs p hp hc rfl c₁))
    have z := fun i => s1 i ζ (w441582 _ hζ)
    choose q hq _ using fun i => hS.w670872 (σ i) (z i) p (sub hp)
    have inj : ∀ i i', w478944 (θ (q i)) (θ (q i')) → i = i' := fun i i' e =>
      s2 i i' (w865250 (hq i).2.2 (hq i').2.2 e)
    refine ⟨L, a1, a2.trans ?_, a3⟩
    have := hn c₀ j (v343061 θ c₀ p ∘ j) ((Set.countable_pi (s := fun _ : κ =>
        ((algebraicClosure (w056248 w340002 1 (v343061 θ c₀ p ∘ j)) ℂ).toSubfield : Set ℂ))
        fun _ => Set.countable_coe_iff.1 (w963267 _)).mono (by
          rintro _ ⟨τ, b, rfl⟩ a
          exact alg c₀ j _ hs τ b.1 b.2.1 b.2.2 a)) (Finset.univ.image q)
      (Finset.forall_mem_image.2 fun i _ => by
        obtain ⟨a, a0, e⟩ := (hq i).2.2
        have e' : ∀ c, θ (q i) c = a * σ i (θ p c) := fun c => by simpa using congrFun e c
        refine ⟨(((((f.w913482 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS).2.2 (σ i) (z i)).2 p (q i) (hq i)).2 _
          fun y hy => s1 i y (w441582 _ hy)).2 S cl).1.1 hp, ?_, funext fun k => ?_⟩
        · rw [e']; exact mul_ne_zero a0 ((map_ne_zero _).2 hc)
        · have := s1 i _ (w582052 (K := w340002) (ζ := 1) (v343061 θ c₀ p ∘ j) k)
          simp only [Function.comp, v343061, map_div₀] at this ⊢
          rw [e', e', mul_div_mul_left _ _ a0, this])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ e => congrArg q (inj i i' e))
    rwa [Finset.card_image_of_injective _ fun i i' e => inj i i' ⟨1, one_ne_zero, by rw [e, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin] at this
  have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) w340002), P ≠ 0 ∧ k ≤ (w + 1) * n + 1 ∧
      P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap w340002 ℂ) (rename c P)) = 0 := by
    by_cases hc : θ p (c 0) = 0
    · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
    obtain ⟨R, r1, r2, w080042⟩ := w424925 (A := w340002) (n := 1 * n) (v343061 θ (c 0) p)
      (((p2 p hp _ hc).2 w).1 (hw.ge.trans (hN.2.2.2.1 _ _ hl))) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := deg _ j hc hj
        exact w582154 (w101697 one_pos (one_pow 1) _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap w340002 _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
      (c ∘ Fin.succ)
    obtain ⟨P, p1, w042049, w182631⟩ := v134199 R r1
    refine ⟨_, P, p1, (r2.trans (by rw [one_mul])).trans (Nat.le_succ _), w042049, ?_⟩
    rw [← v286093.w194596 (w042049.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← w080042, ← w182631]
    congr 2
    funext i
    exact Fin.cases (div_self hc) (fun _ => rfl) i
  obtain ⟨k, P, p1, w042049, w182631, w682313⟩ := this
  refine ⟨map (algebraMap w340002 ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap w340002 ℂ).injective)).2 p1,
    ⟨⟨k, w042049, w182631.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
  rw [← eval_rename, ← map_rename]
  exact (hl hτ).2 _ ⟨k, _, w182631.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ w682313

end w056784.S
