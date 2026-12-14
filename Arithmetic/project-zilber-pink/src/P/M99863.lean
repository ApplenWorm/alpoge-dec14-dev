import P.M82844
import P.M48945
import P.M62228
import P.M51153
import P.M83859
import P.M49642
import P.M91952
import P.M84747

set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Matrix Polynomial w581521.L w581521.LT.A IntermediateField

theorem w547644 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {c : ℂ} (h : ∀ σ : w509195, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K :=
  w810138.w954241.v144756 (w810138.F.w774639 w810138.F.w094303) (K := K.toSubfield) (Module.finBasis ℚ K).equivFun.injective.countable h
theorem w259228 {n : ℕ} {U : w508236 n} {x} (σ : w509195) (h : x ∈ v015092 U) : S σ x ∈ v015092 U :=
  w101330.2 fun φ => w101330.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap)
theorem w330596 {D : w063846} {E} (p : Top.v930451 D E) (q : w670450 D.L.c) : ∃ θ : ℂ, IsIntegral ℚ θ ∧
    (∀ b ∈ E, star b = b → ∃ s : ℚ[X], aeval θ s = b) ∧ ∃ ω : w427199 D.n ℚ, (∀ x, ω * ad D.L ℚ x = ad D.L ℚ x * ω) ∧
      aeval ω (minpoly ℚ θ) = 0 ∧ ∀ (μ : ℂ) v, v ≠ 0 → ω.map (algebraMap ℚ ℂ) *ᵥ v = μ • v → ∃ σ : w509195, σ θ = μ := by
  obtain ⟨θ, t1, t2, w823203, w748634, -⟩ := w031609 p.cm
  have it : IsIntegral ℚ θ := t2.tower_top
  refine ⟨θ, it, fun b w747348 w583709 => ?_, ?_⟩
  · have := adjoin.finiteDimensional it
    exact (Algebra.adjoin_singleton_eq_range_aeval ℚ θ).le ((adjoin_simple_toSubalgebra_of_isAlgebraic it.isAlgebraic).le
      (w547644 ℚ⟮θ⟯ fun σ a => w748634 σ (.refl ℂ) (a θ (mem_adjoin_simple_self ℚ θ)) b w747348 w583709))
  let T : ℂ → Set (w295602 D.n ℂ) := fun μ => {v | ∃ j σ, ∃ x ∈ w492572 D.L (p.P j).e (p.P j).f, σ θ = μ ∧ v = S σ x}
  have z : ∀ i j, i ≠ j → ∀ x ∈ v015092 (p.U i), ∀ y ∈ v015092 (p.U j), w196419 D.L.c ℂ x *ᵥ y = 0 := fun i j n x a y b =>
    w376827 (fun y r => q.w169351 (w376827 (fun x s => by rw [← w600122, w807418]; exact w860166.1 (p.sum.2 i j n s) y r)
      (w466064.2 (w101330.1 a)))) (w466064.2 (w101330.1 b))
  have m : ∀ j σ, ∀ x ∈ w492572 D.L (p.P j).e (p.P j).f, S σ x ∈ Submodule.span ℂ (⋃ μ, T μ) := fun j σ x a =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨_, j, σ, x, a, rfl, rfl⟩)
  have sub : Lie.Sub D.L (Submodule.span ℂ (⋃ μ, T μ)) := fun x a y b =>
    (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap ((B D.L).flip y))).2 (fun x a' =>
      (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap (B D.L x))).2 (fun y b' => by
        obtain ⟨_, i, σ, x, a, -, rfl⟩ := Set.mem_iUnion.1 a'
        obtain ⟨_, j, ρ, y, b, -, rfl⟩ := Set.mem_iUnion.1 b'
        change B D.L (S σ x) (S ρ y) ∈ Submodule.span ℂ (⋃ μ, T μ)
        rcases eq_or_ne i j with rfl | n
        · rw [← w233855 ρ (S σ x), ← w474321]
          exact m i ρ _ (w001567 _ (w259228 _ (w259228 _ (w329597 _ a))) b)
        · exact (congrArg (· ∈ _) (z i j n _ (w259228 _ (w329597 _ a)) _ (w259228 _ (w329597 _ b)))).mpr (zero_mem _)) b) a
  obtain ⟨ω, P, P', d, e, f, g, c⟩ := q.w481399 T (top_unique fun v _ => w222813 (K := ℚ) (U := ⊤) (W := .span ℂ (⋃ μ, T μ)) (fun x _ =>
    (iSup_le fun j x a => gen (p.P j) sub (fun σ i => m j σ _ (w706950 i)) (w101330.2 (w466064.1 (w659246 a))) : ⨆ j, p.U j ≤
      ((Submodule.span ℂ (⋃ μ, T μ)).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)) (p.sum.1.ge trivial))
      (w466064.2 fun _ => trivial)) (by
    rintro _ _ n _ ⟨i, σ, x, a, rfl, rfl⟩ _ ⟨j, ρ, y, b, rfl, rfl⟩
    rcases eq_or_ne i j with rfl | n'
    · exact (w881442 (p.P i)).w067924 (p.w698839 i).1 (fun r => n (r θ t1 w823203)) a b
    · exact z i j n' _ (w259228 _ (w329597 _ a)) _ (w259228 _ (w329597 _ b)))
  have r : ∀ τ : w509195, ω.map τ = ω := fun τ => w891651 (P := P.map τ) (P' := P'.map τ) (by rw [← Matrix.map_mul, e]; simp) fun i => by
    obtain ⟨j, σ, x, a, b, s⟩ := f i
    exact (w768181 τ _ ω).symm.trans ((congrArg _ (g _ _ (f i))).trans ((w768669 τ _ _).trans
      (g _ _ ⟨j, σ.trans τ, x, a, congrArg τ b, congrArg (S τ) s⟩).symm))
  choose w hw using fun i j => mem_bot.1 (w547644 ⊥ fun τ _ => congrFun₂ (r τ) i j)
  obtain rfl : (of w).map (algebraMap ℚ ℂ) = ω := Matrix.ext hw
  have h := (w844219 _ _ _).2 fun i => g _ _ (f i)
  have u := @Matrix.map_injective (Fin D.n) (Fin D.n) _ _ _ (algebraMap ℚ ℂ).injective
  refine ⟨of w, fun x => u (Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)), u ((w149089 _ _ _).trans
    (((w559517 e h).2 fun i => ?_).trans (Matrix.map_zero _ (map_zero _)).symm)), fun μ v a b => ?_⟩
  · exact w600122 (c := D.L.c) (algebraMap ℚ ℂ) x ▸ c _
  · obtain ⟨j, σ, x, a, b, s⟩ := f i
    rw [eval_map_algebraMap, ← b]
    exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom θ _).trans (by rw [minpoly.aeval, map_zero])
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (show P' *ᵥ v ≠ 0 from fun s => a (by rw [← one_mulVec v, ← e, ← mulVec_mulVec, s, mulVec_zero]))
    obtain ⟨j, σ, x, -, s, -⟩ := f i
    exact ⟨σ, s.trans (co e h b hi)⟩
theorem w620783 (r : ℕ) [Fact r.Prime] : ∃ j : PadicAlgCl r →+* ℂ, ∀ σ : w509195, ∃ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν ∧ ν r < 1 ∧
    ∀ a, ν (σ.symm.toRingHom.comp j a) = ‖a‖ := by
  obtain ⟨j⟩ := w293723.w628956.v939934 r
  refine ⟨j.symm.toRingHom.comp (w293723.w628956.co r), fun σ => ⟨(NormedField.toAbsoluteValue ℂ_[r]).comp (f := (σ.trans j).toRingHom)
    (σ.trans j).injective, fun a b => (congrArg norm (map_add (σ.trans j) a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ((congrArg norm ((map_natCast (σ.trans j) r).trans (map_natCast (w293723.w628956.co r) r).symm)).trans (w293723.w628956.w837894 r _)).trans_lt ?_,
    fun a => (congrArg norm ((σ.trans j).apply_symm_apply (w293723.w628956.co r a))).trans (w293723.w628956.w837894 r a)⟩⟩
  rw [← map_natCast (algebraMap ℚ_[r] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem w641148 {D : w063846} {U E} (q : w670450 D.L.c) (f : Top.w042895 D U) (p : Top.v930451 D E) (r : ℕ) [Fact r.Prime]
    (w883369 : Top.w565168 r (Module.finrank ℚ U) E) : w306800.w524132 D r U := by
  obtain ⟨θ, it, t1, ω, w247127, w187560, w850106⟩ := w330596 p q
  obtain ⟨j, hj⟩ := w620783 r
  refine q.w641148 (k := PadicAlgCl r) f.2 f.1 w247127 (minpoly.irreducible it).separable w187560 fun μ v v0 e g g1 g2 α z => ?_
  obtain ⟨σ, hσ⟩ := w850106 (j μ) (j ∘ v) (fun t => v0 (funext fun i => (map_eq_zero j).1 (congrFun t i))) (by
    rw [show ω.map (algebraMap ℚ ℂ) = ((ω.map (algebraMap ℚ ℚ_[r])).map (algebraMap _ (PadicAlgCl r))).map j by ext; simp, ← w026011, e]
    exact funext fun _ => map_mul j _ _)
  obtain ⟨ν, n1, w570428, w074350⟩ := hj σ
  refine w495557 _ ν w074350 μ (fun g g1 g2 x x0 ε ε0 => ?_) g1 g2 z
  obtain ⟨b, w747348, w583709, w462446⟩ := w883369 ν n1 w570428 g g1 g2 x x0 ε ε0
  obtain ⟨s, rfl⟩ := t1 b w747348 w583709
  exact ⟨s, by rwa [show σ.symm.toRingHom.comp j μ = θ from (congrArg σ.symm hσ.symm).trans (σ.symm_apply_apply θ)]⟩
theorem w081909 : w306800.w659548 := fun _ U ⟨f, _, p, _, r, hr, w080042, w883369⟩ =>
  have := Fact.mk hr
  ⟨r, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, w641148 (w208601 hy) f p r w883369⟩⟩

end w581521.w367924
