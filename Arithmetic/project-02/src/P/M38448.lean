import P.M17190

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace w439130.w705092.v262492.w540352
open w772194 (v506607 w142498)

variable {X X' : Type} {n : ℕ}

section w750543
variable [TopologicalSpace X] (W : w166840 X n)

private lemma w244508 (a : ℂ) : W.w750543 fun _ => a := fun _ _ _ => differentiableOn_const a

private lemma w276603 {f g : X → ℂ} (hf : W.w750543 f) (hg : W.w750543 g) : W.w750543 fun x => f x + g x :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma w772980 {f g : X → ℂ} (hf : W.w750543 f) (hg : W.w750543 g) : W.w750543 fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma w854739 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.w750543 (f i)) :
    W.w750543 fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w244508 W 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact w276603 W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma w402828 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.w750543 (f i)) :
    W.w750543 fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w244508 W 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact w772980 W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma w864560 {e : ℕ} {M : X → Matrix (Fin e) (Fin e) ℂ} (hM : ∀ a b, W.w750543 fun x => M x a b) :
    W.w750543 fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact w854739 W _ fun σ _ => w772980 W (w244508 W _) (w402828 W _ fun i _ => hM _ _)

private lemma w008380 {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.w750543 f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.w750543 f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

end w750543

private lemma w911313 {π : X' → X} {s : Set X} {e : ℕ} (h : ∀ x ∈ s, (π ⁻¹' {x}).encard = e)
    {x : X} (hx : x ∈ s) : Nonempty (Fin e ≃ π ⁻¹' {x}) := by
  have hfin : (π ⁻¹' {x}).Finite := Set.finite_of_encard_eq_coe (h x hx)
  have : Finite (π ⁻¹' {x}) := hfin.to_subtype
  have hcard : Nat.card (π ⁻¹' {x}) = e := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, h x hx]
    rfl
  exact ⟨(Finite.equivFinOfCardEq hcard).symm⟩

private lemma w361582 {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℂ) :
    ∑ᶠ z ∈ π ⁻¹' {x}, F z = ∑ b, F (Z b) := by
  set t : Finset X' := Finset.univ.map ⟨fun b => (Z b : X'), Subtype.val_injective.comp Z.injective⟩ with w709570
  have ht : (t : Set X') = π ⁻¹' {x} := by
    ext z
    simp only [w709570, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, rfl⟩
      exact (Z b).2
    · intro hz
      exact ⟨Z.symm ⟨z, hz⟩, by simp⟩
  have h := finsum_mem_coe_finset F t
  rw [ht] at h
  rw [h, w709570, Finset.sum_map]
  rfl

private lemma w849307 {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℝ≥0∞) :
    ∑' z : π ⁻¹' {x}, F z = ∑ b, F (Z b) :=
  (Z.tsum_eq (fun z : π ⁻¹' {x} => F z)).symm.trans (tsum_fintype _)

variable [TopologicalSpace X]

private lemma w655216 [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, w629826, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', w861172, rfl⟩, w315020⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds w629826 ht)
  exact ⟨z', w861172, w315020⟩

variable [TopologicalSpace X']

theorem w157669 (l : v602443) (sep : v692762) (U : w166840 X n) (π : X' → X) (e : ℕ)
    (hU : U.w712291) (hπ : U.v372544 π e) :
    ∃ c : ℕ, ∀ ψ, U.w021741 ψ → dim ((U.pull π).v179057 (ψ ∘ π)) ≤ e * dim (U.v179057 (ψ + (c : ℝ) • U.α)) := by
  classical
  have w217862 : U.w169128 := hU.1
  have cover := l.cover n X X' U π e w217862 hπ
  set P := U.pull π with hP
  have w091366 := l.w793227 n X' P cover.1
  have w279560 := l.w793227 n X U w217862
  obtain ⟨c, hc⟩ := sep n X' P cover.1
  choose! E hE using hc
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨Z₀⟩ := w911313 hπ.2 hx₀
  have w901225 : ∀ a, π (Z₀ a) = x₀ := fun a => (Z₀ a).2
  have w806792 : ∀ a, (Z₀ a : X') ∈ P.Ω := fun a => show π (Z₀ a) ∈ U.Ω by rw [w901225 a]; exact hx₀
  set ε : Fin e → X' → ℂ := fun a => E (Z₀ a) with w262948
  have w010756 : ∀ a, ε a ∈ P.v832321 ((c : ℝ) • P.α) := fun a => (hE _ (w806792 a)).1
  have w333213 : ∀ a, ∀ z ∉ P.Ω, ε a z = 0 := fun a => (w010756 a).2.1
  have w617120 : ∀ x ∉ U.Ω, ∀ (F : X' → ℂ) a, ∑ᶠ z ∈ π ⁻¹' {x}, F z * ε a z = 0 := by
    intro x hx F a
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hz' : z ∉ P.Ω := fun h => hx (by rw [← show π z = x from hz]; exact h)
    rw [w333213 a z hz', mul_zero]
  let T : (X' → ℂ) →ₗ[ℂ] (Fin e → X → ℂ) :=
    { toFun := fun f a x => ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z
      map_add' := fun f g => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := w911313 hπ.2 hx
          simp only [Pi.add_apply, w361582 Z, add_mul, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, w617120 x hx, add_zero]
      map_smul' := fun r f => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := w911313 hπ.2 hx
          simp only [Pi.smul_apply, smul_eq_mul, w361582 Z, RingHom.id_apply, Finset.mul_sum, mul_assoc]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, w617120 x hx, mul_zero] }
  have hT : ∀ f a x, T f a x = ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z := fun _ _ _ => rfl
  set D : X → ℂ := fun x => (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det with w134855
  have w812712 : U.w750543 D := w864560 U fun a b =>
    cover.2.2.2.2.2.2.1 (fun z => ε a z * ε b z) (w772980 P (w010756 a).1 (w010756 b).1)
  have w161990 : ∀ x ∈ U.Ω, ∀ Z : Fin e ≃ π ⁻¹' {x}, D x = (Matrix.of fun a b => ε a (Z b)).det ^ 2 := by
    intro x _ Z
    have hM : (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z) =
        (Matrix.of fun a b => ε a (Z b)) * (Matrix.of fun a b => ε a (Z b)).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, w361582 Z]
    show (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det = _
    rw [hM, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have w341762 : D x₀ ≠ 0 := by
    rw [w161990 x₀ hx₀ Z₀]
    have h1 : (Matrix.of fun a b => ε a (Z₀ b)) = 1 := by
      ext a b
      simp only [Matrix.of_apply, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        exact (hE _ (w806792 a)).2.1
      · refine (hE _ (w806792 a)).2.2 _ ⟨w806792 b, ?_⟩ fun h => hab (Z₀.injective (Subtype.val_injective h)).symm
        show U.p (π (Z₀ b)) = U.p (π (Z₀ a))
        rw [w901225, w901225]
    rw [h1, Matrix.det_one]
    norm_num
  have w441061 : ∀ f, T f = 0 → ∀ z ∈ P.Ω, D (π z) * f z = 0 := by
    intro f hf z hz
    obtain ⟨Z⟩ := w911313 (x := π z) hπ.2 hz
    set M := Matrix.of fun a b => ε a (Z b) with w357003
    set v : Fin e → ℂ := fun b => f (Z b) with w826706
    have w975856 : Matrix.mulVec M v = 0 := by
      funext a
      have h : ∑ b, f (Z b) * ε a (Z b) = 0 := by
        have h0 := congrFun (congrFun hf a) (π z)
        rw [hT, w361582 Z] at h0
        simpa using h0
      simp only [Matrix.mulVec, dotProduct, w357003, w826706, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have w557112 : ∀ b, M.det * v b = 0 := by
      have h1 : Matrix.mulVec (M.adjugate * M) v = M.det • v := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, w975856, Matrix.mulVec_zero] at h1
      intro b
      simpa using (congrFun h1 b).symm
    have hzb := w557112 (Z.symm ⟨z, rfl⟩)
    simp only [w826706, Equiv.apply_symm_apply] at hzb
    rw [w161990 (π z) hz Z, pow_two, mul_assoc, hzb, mul_zero]
  have w692779 : P.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) :=
    w655216 hπ.1 (w279560.2.2.2.2.2.2.1 hU.2.isPreconnected D w812712 ⟨x₀, hx₀, w341762⟩).1
  have w749115 : ∀ ψ, ∀ f ∈ P.v179057 (ψ ∘ π), ∀ a, T f a ∈ U.v179057 (ψ + (c : ℝ) • U.α) := by
    intro ψ f hf a
    obtain ⟨w056795, -, w035823⟩ := hf
    obtain ⟨w276514, -, C, hC⟩ := w010756 a
    refine ⟨cover.2.2.2.2.2.2.1 (fun z => f z * ε a z) (w772980 P w056795 w276514), fun x hx => w617120 x hx f a, ?_⟩
    set C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    have key : ∀ x ∈ U.Ω, ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)) ≤
        ENNReal.ofReal (e * C₀) * ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)) := by
      intro x hx
      obtain ⟨Z⟩ := w911313 hπ.2 hx
      have w931850 : ∀ b, π (Z b) = x := fun b => (Z b).2
      have w323015 : ∀ b, (Z b : X') ∈ P.Ω := fun b => show π (Z b) ∈ U.Ω by rw [w931850 b]; exact hx
      have w567088 : ∀ b, ‖ε a (Z b)‖ ^ 2 ≤ C₀ * Real.exp (c * U.α x) := by
        intro b
        have h : ‖ε a (Z b)‖ ^ 2 ≤ C * Real.exp (c * U.α (π (Z b))) := hC _ (w323015 b)
        rw [w931850 b] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [hT, w361582 Z, w849307 Z (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)))]
      simp only [Function.comp_apply, w931850, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
        calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ (∑ b, ‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
          _ ≤ e * ∑ b, (‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖f (Z b)‖ * ‖ε a (Z b)‖)
              simpa using this
          _ ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
              gcongr with b
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (w567088 b) (sq_nonneg _)
      have w354342 : Real.exp (c * U.α x) * Real.exp (-(ψ x + c * U.α x)) = Real.exp (-ψ x) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 * Real.exp (-(ψ x + c * U.α x))
          ≤ (e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x))) * Real.exp (-(ψ x + c * U.α x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = e * C₀ * ∑ b, ‖f (Z b)‖ ^ 2 * Real.exp (-ψ x) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← w354342]
            ring
    calc U.v296260 (fun x => ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)))
        ≤ U.v296260 (fun x => ENNReal.ofReal (e * C₀) *
            ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) :=
          lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
      _ = ENNReal.ofReal (e * C₀) * P.v296260 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) := by
          rw [cover.2.2.2.2.2.2.2.1]
          simp only [w166840.v296260, ENNReal.tsum_mul_left]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top w035823
  refine ⟨c, fun ψ hψ => ?_⟩
  have w123776 : U.w021741 (ψ + (c : ℝ) • U.α) :=
    Submodule.add_mem _ hψ (Submodule.smul_mem _ _ (Submodule.subset_span (l.w998366 n X U w217862).2.2.2.2.2.2.1))
  set A := U.v179057 (ψ + (c : ℝ) • U.α)
  have : Module.Finite ℂ (Submodule.span ℂ A) := ((l.w329465 n X U w217862).2 _ w123776).1
  have hle : Submodule.span ℂ (P.v179057 (ψ ∘ π)) ≤
      (Submodule.pi Set.univ fun _ : Fin e => Submodule.span ℂ A).comap T :=
    Submodule.span_le.mpr fun f hf => by
      simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_pi]
      exact fun a _ => Submodule.subset_span (w749115 ψ f hf a)
  let Φ : Submodule.span ℂ (P.v179057 (ψ ∘ π)) →ₗ[ℂ] (Fin e → Submodule.span ℂ A) :=
    { toFun := fun g a => ⟨T g a, Submodule.mem_pi.mp (hle g.2) a (Set.mem_univ a)⟩
      map_add' := fun g h => by
        funext a
        ext1
        simp [map_add]
      map_smul' := fun r g => by
        funext a
        ext1
        simp [map_smul] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hg⟩ hΦ
    have w137398 : T g = 0 := by
      funext a x
      exact congrArg (fun w : Fin e → Submodule.span ℂ A => ((w a : Submodule.span ℂ A) : X → ℂ) x) hΦ
    obtain ⟨w886727, w519219⟩ := w008380 P (fun f hf => ⟨hf.1, hf.2.1⟩) hg
    have hcont := w091366.2.2.2.2.2.1 g w886727
    have heq : EqOn g 0 P.Ω := by
      refine EqOn.of_subset_closure (s := π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) ?_ hcont continuousOn_const
        (fun z hz => hz.1) w692779
      intro z hz
      have := w441061 g w137398 z hz.1
      exact (mul_eq_zero.mp this).resolve_left hz.2
    ext1
    funext z
    by_cases hz : z ∈ P.Ω
    · exact heq hz
    · exact w519219 z hz
  calc dim (P.v179057 (ψ ∘ π)) ≤ Module.finrank ℂ (Fin e → Submodule.span ℂ A) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = e * dim A := by
        rw [Module.finrank_pi_fintype]
        simp [dim]

end w439130.w705092.v262492.w540352
