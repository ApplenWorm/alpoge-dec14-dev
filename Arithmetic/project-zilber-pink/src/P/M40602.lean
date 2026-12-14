import P.M29067
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w172291
open Matrix Filter Topology w581521.L Polynomial
variable {D : w063846} {U : w508236 D.n} {F K : Type} [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] {π : w427199 D.n F}
  {α : w427199 D.n ℚ} {y : w295602 D.n ℝ} {x : w295602 D.n ℚ}

theorem w733864 (q : ℚ) : algebraMap F K (algebraMap ℚ F q) = algebraMap ℚ K q :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)) q
theorem w304079 (a : w427199 D.n ℚ) : (algebraMap F K).mapMatrix (w246276 F a) = w246276 K a := Matrix.ext fun _ _ => w733864 _
theorem w370625 (h : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (w295602 D.n ℚ)))) (W : Submodule K (w295602 D.n K))
    (hW : ∀ x ∈ U, algebraMap ℚ K ∘ x ∈ W) : ∀ x, (algebraMap F K).mapMatrix π *ᵥ x ∈ W :=
  top (W.comap (mulVecLin _)) (algebraMap F K) fun x => by
    show (algebraMap F K).mapMatrix π *ᵥ (algebraMap F K ∘ x) ∈ W
    rw [w101144]
    refine Submodule.span_le (p := (W.restrictScalars F).comap ((Algebra.linearMap F K).compLeft _)) |>.2 ?_ (h x)
    rintro _ ⟨z, hz, rfl⟩
    show algebraMap F K ∘ algebraMap ℚ F ∘ z ∈ W
    rw [show algebraMap F K ∘ algebraMap ℚ F ∘ z = algebraMap ℚ K ∘ z from funext fun _ => w733864 _]
    exact hW z hz
theorem w353393 (h : w901829 D α y x) : ∃ P : ℚ[X], α = aeval (ad D.L ℚ x) P := by
  have := h.2.2.2.2.le (Algebra.self_mem_adjoin_singleton ℚ α)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem w727084 (h : w901829 D α y x) : ∃ P : ℚ[X], ad D.L ℚ x = aeval α P := by
  have := h.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem w499718 {c} (h : c ∈ v074069 D K) (P : ℚ[X]) : aeval c P ∈ v074069 D K :=
  Algebra.adjoin_le (S := (v074069 D K).restrictScalars ℚ) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℚ c)
theorem w635760 (h : w901829 D α y x) : w246276 K α ∈ v074069 D K := by
  obtain ⟨P, rfl⟩ := w353393 h
  rw [← aeval_algHom_apply, w355513]
  exact w499718 (w683787 _) P
theorem w455305 {p c c' : w427199 D.n K} (ψ χ : w427199 D.n K →ₗ[K] w427199 D.n K) (h : ∀ m, ψ (p * c ^ m) = χ (p * c' ^ m)) (P : ℚ[X]) :
    ψ (p * aeval c P) = χ (p * aeval c' P) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial m a => simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul_of_tower, h]

theorem w329105 (el : w159209) (w797567 : w684183) : w523965 := by
  intro D U F K _ _ _ _ _ π t s h1 h2 c hc S hS O hO p 𝒜 B
  have cF : w823596 π := ⟨h1, fun x => (h2 x).1, fun x => (h2 x).2.1⟩
  have w067778 : w823596 p := cF.map (algebraMap F K)
  have G : ∀ W : Submodule K (w295602 D.n K), (∀ x ∈ W, ∀ y ∈ W, ad D.L K x *ᵥ y ∈ W) → (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, w901829 D α y x →
      algebraMap ℚ K ∘ x ∈ W) → ∀ x, p *ᵥ x ∈ W := fun W a b => w370625 (fun x => (h2 x).2.2) W
    (gen el t s hc hS hO W a fun α y hy x e o => b α ⟨⟨y, hy, x, e⟩, o⟩ y hy x e)
  refine ⟨fun z az hz zp => ?_, fun ℰ δ δ' ρ w816496 mδ nd hρ tr => ?_⟩
  · have w872534 := (isUnit_iff_isUnit_det _).2 az.1
    have := G (LinearMap.eqLocus (mulVecLin (z * p)) (mulVecLin p)) (fun x a y b => ?_) fun α a y _ x e => w046210 (D := D) ?_
    · refine mulVec_injective (funext fun x => ?_)
      have : (z * p) *ᵥ p *ᵥ x = p *ᵥ p *ᵥ x := this x
      rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, w067778.id] at this
    · have a : (z * p) *ᵥ x = p *ᵥ x := a
      have b : (z * p) *ᵥ y = p *ᵥ y := b
      show (z * p) *ᵥ _ = p *ᵥ _
      rw [← mulVec_mulVec] at a b ⊢
      rw [w067778.w059037, w954675.w059037 az.2, a, b]
    · obtain ⟨P, hP⟩ := w727084 e
      have m := w635760 (K := K) e
      have := w455305 (p := p) (c := w246276 K α) (c' := w246276 K α) (LinearMap.mulLeft K z) (LinearMap.mulRight K z) (fun k => by
        show z * _ = _ * z
        induction k with
        | zero => rw [pow_zero, mul_one, zp]
        | succ k ih => rw [pow_succ', w067778.mul m, ← mul_assoc, show z * (p * w246276 K α) = p * w246276 K α * z from hz α a, mul_assoc, ih, ← mul_assoc]) P
      rw [aeval_algHom_apply, ← hP, w355513, w067778.l] at this
      show ad D.L K ((z * p) *ᵥ _) = ad D.L K (p *ᵥ _)
      rw [← mulVec_mulVec]
      exact w872534.mul_right_cancel ((az.2 _).symm.trans this)
  rcases Nat.eq_zero_or_pos D.n with n0 | n0
  · haveI : IsEmpty (Fin D.n) := by rw [n0]; infer_instance
    exact ⟨1, ⟨by simp, fun _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let ι := {w : List (w427199 D.n ℚ) // (∀ α ∈ w, α ∈ 𝒜) ∧ w.length ≤ D.n ^ 2}
  have w383109 : ∀ w : List (w427199 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w246276 F w.prod ∈ v074069 D F := fun w a => by
    rw [map_list_prod]
    exact list_prod_mem fun b hb => by
      obtain ⟨α, m, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨y, -, x, e⟩, -⟩ := a α m
      exact w635760 e
  have rc : ∀ α ∈ 𝒜, ∃ c ∈ v074069 D K, ρ α = p * c := fun α a => by
    obtain ⟨y, hy, x, e⟩ := a.1
    obtain ⟨x', h⟩ := hρ α a y hy x e
    obtain ⟨P, hP⟩ := w353393 e
    exact ⟨_, w499718 (w683787 x') P, (h P).1 hP⟩
  have w641249 : ∀ w : List (w427199 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ∃ c ∈ v074069 D K, p * (w.map ρ).prod = p * c := fun w => by
    induction w with
    | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
    | cons α w ih =>
      intro a
      obtain ⟨c, c1, c2⟩ := rc α (a α List.mem_cons_self)
      obtain ⟨d, d1, d2⟩ := ih fun y hy => a y (List.mem_cons_of_mem _ hy)
      exact ⟨c * d, mul_mem c1 d1, by
        rw [List.map_cons, List.prod_cons, c2, ← mul_assoc, ← mul_assoc, w067778.id, mul_assoc, w067778.mul c1, d2, ← w067778.mul c1]⟩
  let a := fun w : List (w427199 D.n ℚ) => π * w246276 F w.prod
  let a' := fun w : List (w427199 D.n ℚ) => p * (w.map ρ).prod
  have am : ∀ w v, (∀ α ∈ w, α ∈ 𝒜) → a w * a v = a (w ++ v) ∧ a' w * a' v = a' (w ++ v) := fun w v m =>
    ⟨by simp only [a]; rw [List.prod_append, map_mul, cF.mul (w383109 w m)], by
      obtain ⟨c, c1, c2⟩ := w641249 w m
      simp only [a']
      rw [List.map_append, List.prod_append, ← mul_assoc p, c2, ← w067778.mul c1, mul_assoc]⟩
  have red : ∀ B₁ ≤ v074069 D F, (∀ x, ad D.L F (π *ᵥ x) ∈ B₁) → ∀ c ∈ v074069 D F, ∃ b ∈ B₁, π * b = π * c := fun B₁ le h c hc =>
    cF.v777704 ((Subalgebra.toSubmodule B₁).map (LinearMap.mulLeft F π)) ⟨1, one_mem B₁, mul_one π⟩
      (fun x => ⟨_, h x, by rw [← cF.l]; exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) h1)⟩)
      (fun _ _ _ _ ⟨u, u1, w780697⟩ ⟨v, v1, v2⟩ => ⟨u * v, B₁.mul_mem u1 v1, by rw [← w780697, ← v2]; exact cF.mul (le u1) v⟩) hc
  have sp : ∀ c ∈ v074069 D F, π * c ∈ Submodule.span F (Set.range fun w : ι => a w.1) := fun c m => by
    obtain ⟨b, w747348, w583709⟩ := red (Algebra.adjoin F (w246276 F '' 𝒜)) (Algebra.adjoin_le (by
      rintro _ ⟨α, ⟨⟨y, -, x, e⟩, -⟩, rfl⟩; exact w635760 e)) (w370625 (K := F) (fun x => (h2 x).2.2)
        ((Subalgebra.toSubmodule (Algebra.adjoin F (w246276 F '' 𝒜))).comap (w447472 D.L F)) (gen el t s hc hS hO _ (fun x hx y hy => by
          show ad D.L F _ ∈ Algebra.adjoin F (w246276 F '' 𝒜)
          rw [w343292]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)) fun α y hy x e o => by
          show ad D.L F _ ∈ Algebra.adjoin F (w246276 F '' 𝒜)
          rw [← w355513]
          exact w965151 _ (fun b k => by
            rw [show b = α from k]
            exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (show α ∈ 𝒜 from ⟨⟨y, hy, x, e⟩, o⟩)))
            (e.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)))) c m
    rw [← w583709]
    refine Submodule.span_le (p := (Submodule.span F (Set.range fun w : ι => a w.1)).comap (LinearMap.mulLeft F π)) |>.2 ?_ (w951711 _ _ w747348)
    rintro _ ⟨w, w247127, w187560, rfl⟩
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at w187560
    exact Submodule.subset_span ⟨⟨w, w247127, w187560⟩, congrArg (π * ·) (map_list_prod (w246276 F) w)⟩
  have w849597 : w246276 F δ ∈ v074069 D F := w965151 _ (by rintro _ ⟨x, -, rfl⟩; rw [w355513]; exact w683787 _) mδ
  obtain ⟨⟨η, w305028⟩, w449444⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F (⟨_, w849597⟩ : v074069 D F))).1
    (fun u v e => Subtype.ext ((w816496.map (w246276 F)).mul_left_cancel (congrArg Subtype.val e))) 1
  replace w449444 : w246276 F δ * η = 1 := congrArg Subtype.val w449444
  have w748115 : B ≤ v074069 D F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact w683787 _)
  let w934579 := Submodule.span K (Set.range fun w : ι => (a w.1).map (algebraMap F K))
  have w456038 : ∀ c ∈ v074069 D F, (algebraMap F K).mapMatrix (π * c) ∈ w934579 := fun c m =>
    Submodule.span_le (p := (w934579.restrictScalars F).comap (Algebra.ofId F K).mapMatrix.toLinearMap) |>.2
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span (R := K) ⟨w, rfl⟩) (sp c m)
  have w475049 : w934579 * w934579 ≤ w934579 := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have := w456038 _ (mul_mem (w383109 w.1 w.2.1) (w383109 v.1 v.2.1))
    rwa [cF.mul (w383109 w.1 w.2.1), map_mul] at this
  have w303567 : ∀ c ∈ v074069 D K, p * c ∈ w934579 := fun c m => w067778.v777704 w934579 (by simpa using w456038 1 (one_mem _))
    (top (w934579.comap (LinearMap.mulLeft K p ∘ₗ w447472 D.L K)) (algebraMap F K) fun x => by
      have := w456038 _ (w683787 x)
      rwa [map_mul, w600122] at this) (fun _ _ _ _ u v => w475049 (Submodule.mul_mem_mul u v)) m
  have w069996 : ∀ ε ∈ ℰ, ∀ w : List (w427199 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 →
      (ε.map (algebraMap F K) * δ' * a' w).trace = algebraMap F K (ε * w246276 F δ * a w).trace := fun ε m w u v => by
    have := tr ε m w u v
    rwa [show (δ * w.prod).map (algebraMap ℚ F) = w246276 F δ * w246276 F w.prod from map_mul (w246276 F) _ _, mul_assoc _ p, ← mul_assoc (ε * π),
      mul_assoc ε π, cF.w067924 w849597, ← mul_assoc ε, mul_assoc _ π] at this
  obtain ⟨ψ, w997924, w693812⟩ := w797567 F K ι (ℰ × ι) D.n (fun w => a w.1) (fun w => a' w.1) (fun m => m.1.1 * w246276 F δ * a m.2.1)
    (fun m => m.1.1.map (algebraMap F K) * δ' * a' m.2.1)
    (fun w v => by rw [← cF.mul (w383109 w.1 w.2.1)]; exact sp _ (mul_mem (w383109 w.1 w.2.1) (w383109 v.1 v.2.1))) (fun b hb h => by
      obtain ⟨b, w747348, rfl⟩ := Submodule.span_le (p := (Subalgebra.toSubmodule B).map (LinearMap.mulLeft F π)) |>.2 (by
        rintro _ ⟨w, rfl⟩; exact red B w748115 (fun x => Algebra.subset_adjoin ⟨x, rfl⟩) _ (w383109 w.1 w.2.1)) hb
      refine nd b w747348 fun ε m b' m' => ?_
      have : (ε * w246276 F δ * (π * (η * b')) * (π * b)).trace = 0 := Submodule.span_le (p := LinearMap.ker (traceLinearMap _ F F ∘ₗ
        LinearMap.mulRight F (π * b) ∘ₗ LinearMap.mulLeft F (ε * w246276 F δ))) |>.2 (by rintro _ ⟨w, rfl⟩; exact h (⟨ε, m⟩, w))
        (sp _ (mul_mem w305028 (w748115 m')))
      rwa [mul_assoc, ← cF.mul (mul_mem w305028 (w748115 m')), ← mul_assoc, mul_assoc ε, ← cF.w067924 w849597, ← mul_assoc, ← mul_assoc, mul_assoc ε,
        mul_assoc π, w449444, mul_one] at this)
    (fun w => by obtain ⟨c, c1, c2⟩ := w641249 w.1 w.2.1; exact (congrArg (· ∈ w934579) c2).mpr (w303567 c c1)) fun ⟨ε, u⟩ w v => by
      have w780697 := u.2.2
      have w187560 := w.2.2
      have v2 := v.2.2
      simp only [mul_assoc _ (a u.1), mul_assoc _ (a' u.1), (am _ _ w.2.1).1, (am _ _ w.2.1).2, (am _ _ u.2.1).1, (am _ _ u.2.1).2]
      exact ⟨w069996 _ ε.2 _ (List.forall_mem_append.2 ⟨u.2.1, w.2.1⟩) (by rw [List.length_append]; omega), w069996 _ ε.2 _
        (List.forall_mem_append.2 ⟨u.2.1, List.forall_mem_append.2 ⟨w.2.1, v.2.1⟩⟩) (by simp only [List.length_append]; omega)⟩
  have q0 : ψ p = p := by simpa [a, a'] using w997924 ⟨[], by simp, Nat.zero_le _⟩
  have w087246 : ∀ α ∈ 𝒜, ψ (p * w246276 K α) = ρ α := fun α m => by
    obtain ⟨c, -, c2⟩ := rc α m
    have : ψ ((algebraMap F K).mapMatrix (π * w246276 F [α].prod)) = p * ([α].map ρ).prod :=
      w997924 ⟨[α], by simpa using m, Nat.one_le_pow _ _ n0⟩
    rwa [map_mul, w304079, List.map_singleton, List.prod_singleton, List.prod_singleton, c2, ← mul_assoc, w067778.id, ← c2] at this
  have w105579 : ∀ c ∈ v074069 D K, ∀ d ∈ v074069 D K, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d) := fun c u d v => w693812 _ (w303567 c u) _ (w303567 d v)
  obtain ⟨u, u1, w780697, w991243, u4⟩ := v905798 w067778 ψ q0 w105579 fun x => by
    obtain ⟨x', h⟩ := G ((LinearMap.range (w447472 D.L K ∘ₗ mulVecLin p)).comap (ψ.toLinearMap ∘ₗ w447472 D.L K ∘ₗ mulVecLin p))
      (fun x ⟨x', u⟩ y ⟨y', v⟩ => ⟨ad D.L K x' *ᵥ y', by
        have u : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ x)) := u
        have v : ad D.L K (p *ᵥ y') = ψ (ad D.L K (p *ᵥ y)) := v
        show ad D.L K (p *ᵥ _) = ψ (ad D.L K (p *ᵥ _))
        rw [w067778.w059037, w067778.w059037, w343292, w343292, u, v, map_sub, ← w067778.l, ← w067778.l, w105579 _ (w683787 x) _ (w683787 y), w105579 _ (w683787 y) _ (w683787 x)]⟩)
      (fun α m y hy x e => by
        obtain ⟨x', h⟩ := hρ α m y hy x e
        obtain ⟨P, hP⟩ := w727084 e
        obtain ⟨c, c1, c2⟩ := rc α m
        have := w455305 (p := p) (c := w246276 K α) (c' := ρ α) ψ.toLinearMap LinearMap.id (fun k => by
          show ψ _ = p * _
          induction k with
          | zero => rw [pow_zero, pow_zero, mul_one, q0]
          | succ k ih =>
            rw [pow_succ, w067778.mul (pow_mem (w635760 e) k), w105579 _ (pow_mem (w635760 e) k) _ (w635760 e), ih, w087246 α m, pow_succ, mul_assoc]) P
        rw [aeval_algHom_apply, ← hP, w355513, ← (h P).2 hP, w067778.l, w067778.l] at this
        exact ⟨x', this.symm⟩) x
    have h : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ p *ᵥ x)) := h
    rw [mulVec_mulVec, w067778.id] at h
    exact ⟨x', h.symm⟩
  refine ⟨u, u1, w780697, w991243, fun α m => ?_⟩
  obtain ⟨y, -, x, e⟩ := m.1
  rw [← w087246 α m, u4 _ (w635760 e), ← mul_assoc]; rfl

end w581521.w240050.w172291
