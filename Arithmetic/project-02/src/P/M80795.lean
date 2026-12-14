import P.M72587
import P.M21405

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388.w846893.w270500 (w405203 w195429 w023259 w682818)

namespace w865493

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

abbrev w796729 (n : ℕ) (f : ι → ι') : v973332 (fun _ : ι => n) → v973332 (fun _ : ι' => n) :=
  w405203 (w103486 := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

theorem w371992 (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (w796729 n f) : w090445 p n ι →ₐ[w080701.w702044 p] w090445 p n ι').toRingHom (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact w023259 (p := p) (K := w080701.w702044 p) (w103486 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

theorem w995019 (f : ι → ι') (x : MvPolynomial ι K) :
    rename (w796729 n f) (w199037 p (fun _ : ι => n) K x) = w199037 p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (w796729 n f)).comp (w199037 p (fun _ : ι => n) K) = (w199037 p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w199037, w199037, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (w023259 (p := p) (K := K) (w103486 := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

theorem w567318 (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (w090445 p n ι)) (r' : κ' → WittVector p (w090445 p n ι'))
    (hr : ∀ i j, rename (w796729 n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q : v129527 (w080701.w702044 p) fun _ : κ => n) :
    rename (w796729 n f) (ev (w080701.w702044 p) (fun _ : κ => n) r Q) =
      ev (w080701.w702044 p) (fun _ : κ' => n) r' (rename (w796729 n g) Q) := by
  have h : (rename (w796729 n f)).comp (ev (w080701.w702044 p) (fun _ : κ => n) r) =
      (ev (w080701.w702044 p) (fun _ : κ' => n) r').comp (rename (w796729 n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, w695311, rename_X, w695311]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

theorem w753475 (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (w090445 p n ι))
    (r' : κ' → WittVector p (w090445 p n ι')) (hr : ∀ i j, rename (w796729 n f) ((r i).coeff j) = (r' (g i)).coeff j)
    (P : w090445 p n ι) (hP : P ∈ w783971 p (w080701.w702044 p) n k r) :
    rename (w796729 n f) P ∈ w783971 p (w080701.w702044 p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (w796729 n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩, (w567318 f g r r' hr Q).symm⟩
  · exact w439130.A.w434257 g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact w682818 (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

theorem w659208 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

theorem w557755 (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (map (Int.castRingHom (w906888.v608917 p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end w865493

open w865493 in
theorem w771927 : w865493 := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (w796729 n f) := by
    have h := w195429 (p := p) (K := w080701.w702044 p) (w103486 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (w796729 n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← w371992 f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ w712334 p n k ρ, φ P ∈ w712334 p n k ρ' := by
    intro P hP
    rw [hφ]
    exact w659208 _ (w753475 k f g _ _ hr) (fun x hx => w682818 (φ := f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, w899055, w899055, w995019, map_rename]
  · rw [hφ]
    exact w682818 (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (w796729 n f) ((eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p))
        (map (Int.castRingHom (w906888.v608917 p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (w317477 p (fun _ : ι' => n) (w080701.w702044 p))
          (map (Int.castRingHom (w906888.v608917 p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [w557755, w557755]
      exact hr i j
    have hU : rename (w796729 n f) (w199037 p (fun _ : ι => n) (w080701.w702044 p) (X u)) =
        w199037 p (fun _ : ι' => n) (w080701.w702044 p) (X (f u)) := by
      rw [w995019, rename_X]
    simp only [w906888.w793878, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨w682818 (φ := f) (fun _ => rfl) h1, w682818 (φ := f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine w659208 _ (fun x hx => ?_) (fun x hx => w682818 (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (w753475 k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end w439130.Flat
