import P.M86749
import P.M34072
import P.M95768
import P.M76441
import P.M38827

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Module NumberField w581521.L w581521.w234091 w581521.E w810138.w250134
open w692049 (w793557 v080436 v155653)
open scoped IntermediateField

abbrev w239167 (k : w870640) : Subgroup (ℂ ≃+* ℂ) := fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)
theorem w183225 {k : w870640} {σ : ℂ ≃+* ℂ} : σ ∈ w239167 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
open Polynomial in
theorem w433644 (f1 : w230523.w459039) {k k₂ : w870640} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k₂] {H : Subgroup (w239167 k)} (i : H.index ≠ 0)
    (h : ∀ g : w239167 k, g.1 ∈ w239167 k₂ → g ∈ H) : ∃ k' : w870640, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * H.index ∧ ∀ g : w239167 k, g.1 ∈ w239167 k' → g ∈ H := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k₂
  have h1 : ∀ g : w239167 k, g.1 θ = θ → g ∈ H := fun g e => h g (w183225.2 fun a u => DFunLike.congr_fun
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).1 hθ
      (a₁ := g.1.toRingHom.toRatAlgHom.comp k₂.val) (a₂ := k₂.val) e) ⟨a, u⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset ℂ, ∀ z, z ∈ O ↔ ∃ g ∈ H, g.1 θ = z := Set.Finite.exists_finset
    ((Set.finite_range fun φ : k₂ →ₐ[ℚ] ℂ => φ θ).subset fun _ ⟨g, _, e⟩ => ⟨g.1.toRingHom.toRatAlgHom.comp k₂.val, e⟩)
  have h2 : ∀ σ : ℂ ≃+* ℂ, (∏ z ∈ O, (X - C z)).map σ.toRingHom = ∏ z ∈ O, (X - C (σ z)) := fun σ => by simp [Polynomial.map_prod]
  have h3 : ∀ g ∈ H, ∀ j, g.1 ((∏ z ∈ O, (X - C z)).coeff j) = (∏ z ∈ O, (X - C z)).coeff j := fun g u j =>
    (coeff_map g.1.toRingHom j).symm.trans (congrArg (coeff · j) ((h2 g.1).trans (Finset.prod_nbij' g.1 g⁻¹.1
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g * g', H.mul_mem u w.1, congrArg g.1 w.2⟩)
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem u) w.1, congrArg g⁻¹.1 w.2⟩)
      (fun z _ => g.1.symm_apply_apply z) (fun z _ => g.1.apply_symm_apply z) fun _ _ => rfl)))
  haveI := H.fintypeOfIndexNeZero i
  obtain ⟨k', a1, a2, a3, w560602⟩ := f1 k (∏ z ∈ O, (X - C z)).support (fun j => (∏ z ∈ O, (X - C z)).coeff j)
    (Finset.univ.image fun (q : w239167 k ⧸ H) j => q.out.1 ((∏ z ∈ O, (X - C z)).coeff j)) fun σ u => by
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, w183225.2 u⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun j => by rw [e]; exact congrArg σ (h3 g.1 g.2 j)⟩
  refine ⟨k', a1, a2, a3.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm)), fun g u => ?_⟩
  have h4 : (∏ z ∈ O, (X - C z)).map g.1.toRingHom = ∏ z ∈ O, (X - C z) := Polynomial.ext fun j => (coeff_map _ j).trans
    (w183225.1 u _ ((em _).elim (fun v => w560602 ⟨j, v⟩) fun v => notMem_support_iff.1 v ▸ zero_mem k'))
  have h5 := congrArg (eval (g.1 θ)) ((h2 g.1).symm.trans h4)
  rw [eval_prod, eval_prod, Finset.prod_eq_zero ((hO θ).2 ⟨1, H.one_mem, rfl⟩) (by simp), eq_comm, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, v, e⟩ := h5
  obtain ⟨g', w, rfl⟩ := (hO _).1 v
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  exact (H.mul_mem_cancel_left (H.inv_mem w)).1 (h1 _ ((congrArg g'⁻¹.1 e).trans (g'.1.symm_apply_apply _)))

variable {D : w063846} {C : D.v410370} {y : w295602 D.n ℝ} {k : w870640}
theorem v456095 (c2 : F.w171972) (h : y ∈ D.X) {β : w473129 D.n} (b : β ∈ D.w499190 3) (e : v089970 β y = y) : β = 1 := by
  have w : D.v460018 ⊥ y = {y} := Set.eq_singleton_iff_unique_mem.2 ⟨v286093.w529582 h, fun x u => sub_eq_zero.1
    ((w934931 (W := ⊥)).2 (fun a v => (Submodule.mem_bot ℚ).1 v ▸ funext fun _ => Rat.cast_zero) u.2)⟩
  have := (c2 D ⊥ y β b ⟨v286093.w536226 h, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (ext_iff_mulVec.2 fun a => w143237 ((w680328 _ a).trans ((this _ (w860166.2 fun x u => by
    rw [(Submodule.mem_bot ℚ).1 u, w611040, zero_mulVec])).trans (congrArg w684624 (one_mulVec a).symm))))
theorem w754151 (m0 : v132643) {σ y' u u'} (a : C.w180751 σ y y u) (b : C.w180751 σ y y' u') :
    ∃ β ∈ D.w499190 3, y' = v089970 β y ∧ ∀ N, 0 < N → w217210 N (u' N) (β.1 * u N) := by
  simpa using (m0 D (w964141 C) σ y y u a).2.1 1 (one_mem _) y' u' ((v286093.v834731 y).symm ▸ b)
theorem v584265 (c2 : F.w171972) (m0 : v132643) {σ u u'} (a : C.w180751 σ y y u) (b : C.w180751 σ y y u') (N : ℕ) (p : 0 < N) : w217210 N (u' N) (u N) := by
  obtain ⟨β, w747348, w583709, w462446⟩ := w754151 m0 a b
  simpa [v456095 c2 (C.wf _ _ _ _ a).1 w747348 w583709.symm] using w462446 N p
theorem w912113 {M M' : ℕ} (d : M ∣ M') : D.w499190 M' ≤ D.w499190 M := Subgroup.closure_mono fun _ h => ⟨h.1, w825642 d h.2⟩
theorem w955998 (lv : F.w249175) (c2 : F.w171972) (m0 : v132643) (w748634 : w276988) (h : C.w231743 k y) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ∃ k₂ : w870640,
    FiniteDimensional ℚ k₂ ∧ ∀ σ ∈ w239167 k₂, ∀ u, C.w180751 σ y y u → w217210 M (u M) 1 := by
  obtain ⟨B, z⟩ := C.base M p d
  haveI := h.2.1
  haveI := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have a1 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ u, C.w180751 σ y y u → ∃ β ∈ D.w499190 3, v089970 β y ∈ D.X ∧ w217210 M (β.1 * u M) 1 ∧
      w810138.w478944 (fun i => σ (C.θ M y i)) (C.θ M (v089970 β y)) := fun σ e u m => by
    obtain ⟨y', u', m', c⟩ := (C.ex M σ p d e).1 y h.1
    obtain ⟨β, w747348, rfl, w462446⟩ := w754151 m0 m m'
    exact ⟨β, w747348, (C.wf _ _ _ _ m').2.1, w917721 (w125699 (w462446 M p)) c, ((C.ex M σ p d e).2 _ _ _ m' c).2.2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y h.1)
  have a2 : ∀ i, IsIntegral ℚ (C.θ M y i / C.θ M y j) := fun i => by
    haveI : Countable (w473129 D.n) := (Units.val_injective (α := w427199 D.n ℤ)).countable (β := Fin D.n → Fin D.n → ℤ)
    refine isIntegral_trans (A := ↥(k ⊔ ℚ⟮C.ζ M⟯)) _ (IsAlgebraic.isIntegral ((w810138.F.w774639 w810138.F.w094303 (k ⊔ ℚ⟮C.ζ M⟯).toSubfield
      N.w334136.w361913).2.1 _ ((Set.countable_range fun β => C.θ M (v089970 β y) i / C.θ M (v089970 β y) j).mono ?_)))
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (w748634 D C k y h).2.1 σ fun a v => s a (le_sup_left (α := w870640) v)
    obtain ⟨β, -, -, -, b⟩ := a1 σ (s _ (le_sup_right (α := w870640) (IntermediateField.mem_adjoin_simple_self ℚ _))) u m
    exact ⟨β, (w566471.w772619 b i j).trans (map_div₀ σ _ _).symm⟩
  refine ⟨.adjoin ℚ (insert (C.ζ M) (Set.range fun i => C.θ M y i / C.θ M y j)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_insert.2 ⟨z.isIntegral, Set.forall_mem_range.2 a2⟩), fun σ s u m => ?_⟩
  replace s := fun a v => w183225.1 s a (IntermediateField.subset_adjoin ℚ _ v)
  obtain ⟨β, w747348, w583709, w462446, t, t0, w810668⟩ := a1 σ (s _ (.inl rfl)) u m
  obtain ⟨γ, c1, w895170⟩ := (B.sep y h.1 _ w583709).1 ⟨t * σ (C.θ M y j) / C.θ M y j, div_ne_zero (mul_ne_zero t0 (σ.map_ne_zero_iff.2 hj)) hj,
    w810668.trans (funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_comm, ← s (C.θ M y i / C.θ M y j) (.inr ⟨i, rfl⟩),
        mul_left_comm, ← map_mul, div_mul_cancel₀ _ hj])⟩
  obtain rfl : γ = β := inv_mul_eq_one.1 (v456095 c2 h.1 (mul_mem (inv_mem (w912113 d c1)) w747348) (by
    rw [v286093.w963817, w895170, ← v286093.w963817, inv_mul_cancel, v286093.v834731]))
  exact w917721 (one_mul (u M) ▸ w125699 (w587449 (((lv D M).1 γ).1 c1).2 w608540) :) w462446
theorem rep (c2 : F.w171972) (m0 : v132643) (w748634 : w276988) (w317680 : w001289) (h : C.w231743 k y) :
    ∃ ρ : w239167 k → ℕ → w427199 D.n ℤ, (∀ g, C.w180751 g.1 y y (ρ g)) ∧ v208099 D ρ := by
  choose ρ m using fun g : w239167 k => (w748634 D C k y h).2.1 g.1 (w183225.1 g.2)
  exact ⟨ρ, m, fun g => have w := C.wf _ _ _ _ (m g); ⟨w.2.2.1, fun N p => ⟨v584265 c2 m0 (u := fun _ => 1) ((C.one y h.1 _ _).2
    ⟨1, one_mem _, (v286093.v834731 y).symm, fun _ _ => w608540⟩) (m 1) N p, fun N' d => w.2.2.2.1 N' N p d,
    fun g' => v584265 c2 m0 (C.mul _ _ _ _ _ _ _ (m g') (m g)) (m (g * g')) N p, fun a => (w.2.2.2.2 N p a).1,
    fun z c => w317680 D C _ _ _ _ (m g) z (fun x => ext_iff_mulVec.2 fun b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (c x trivial).2 b trivial]) N p⟩⟩⟩
theorem w445133 {k' : w870640} (h : C.w231743 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.w231743 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem w671160 {k' : w870640} {η η' : ℝ} (h : C.v489348 k y η) (l : k ≤ k') (e : η ≤ η') : C.v489348 k' y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨l (h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem w405602 {p E E' M M' : ℕ} {v : w793557 p} {x : w295602 D.n ℝ} (h : v155653 C v E M' x y) (l : E ≤ E') (d : M ∣ M') :
    v155653 C v E' M x y := fun κ m f a b => by
  obtain ⟨α, j, a1, a2, a3, ⟨i, A, w560602⟩, w531508⟩ := h κ m f ⟨a.1, a.2.1, fun γ u => a.2.2 γ (w912113 d u)⟩ b
  obtain ⟨c, rfl⟩ := d
  have : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le a2)
  refine ⟨α, j, a1, a2.trans l, a3, ⟨i, (c : ℤ) • A, w560602.trans (Matrix.ext fun _ _ => by
    simp only [w692049.w277309, Matrix.smul_apply, map_apply, smul_eq_mul]; push_cast; ring)⟩, w531508.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 v.hp.1.pos) (by gcongr))
      (pow_nonneg (Real.iSup_nonneg fun _ => v.ν.nonneg _) κ))⟩
variable (S : w911996)
theorem w646030 (f1 : w230523.w459039) (lv : F.w249175) (c2 : F.w171972) (m0 : v132643) (w748634 : w276988) (w317680 : w001289) {M Y : ℕ} {𝒢 : w141995 D M} {η : ℝ}
    (h : (S.C D).w231743 k y) (h' : (S.C D).v489348 k y η) (p : 0 < M) (d : 3 ∣ M) (g : ∀ ρ : w239167 k → _, (∀ g, (S.C D).w180751 g.1 y y (ρ g)) →
      v208099 D ρ → ∃ G₁ : Subgroup (w239167 k), G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢) :
    ∃ k' : w870640, FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ finrank ℚ k * Y ∧ ∀ (k'' : w870640) (X : ℝ), FiniteDimensional ℚ k'' → k' ≤ k'' →
      η ≤ X → finrank ℚ k'' ≤ X → w806778 S M 𝒢 k'' X y := by
  obtain ⟨ρ, m, r⟩ := rep c2 m0 w748634 w317680 h
  obtain ⟨G₁, g1, g2, w731638⟩ := g ρ m r
  have w042049 := pow_pos p 3
  obtain ⟨k₂, _, o⟩ := w955998 lv c2 m0 w748634 h w042049 (d.trans (dvd_pow_self M three_ne_zero))
  let φ : w239167 k →* w427199 D.n (ZMod (M ^ 3)) := ⟨⟨fun g => (ρ g (M ^ 3)).map (Int.castRingHom _), (w014140.1 ((r 1).2 _ w042049).1).trans
    (Matrix.map_one _ (map_zero _) (map_one _))⟩, fun g g' => (w014140.1 (((r g).2 _ w042049).2.2.1 g')).trans Matrix.map_mul⟩
  have i := Subgroup.index_dvd_of_le (le_sup_left : G₁ ≤ G₁ ⊔ φ.ker)
  haveI := h.2.1
  obtain ⟨k', a1, a2, a3, w560602⟩ := w433644 f1 (k₂ := k₂) (ne_zero_of_dvd_ne_zero g1 i) fun g u => Subgroup.mem_sup_right
    ((w014140.1 (o _ u _ (m g))).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  refine ⟨k', a1, a3.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd g1.bot_lt i).trans g2)), fun k'' X f l e e' =>
    ⟨w445133 h (a2.trans l) f, w671160 h' (a2.trans l) e, e', fun u ⟨σ, s, w⟩ => ?_⟩⟩
  obtain ⟨a, u1, b, w780697, w991243⟩ := Subgroup.mem_sup_of_normal_right.1 (w560602 ⟨σ, w183225.2 fun a v => s a (l (a2 v))⟩
    (w183225.2 fun a v => s a (l v)))
  have := congrArg φ w991243
  rw [map_mul, w780697, mul_one] at this
  exact Set.mem_of_eq_of_mem ((w014140.1 (v584265 c2 m0 (m ⟨σ, _⟩) w _ w042049)).trans this.symm) (w731638 a u1)
variable {S} {U 𝔱 : w508236 D.n} {t x δ} {E E' : ℕ}
theorem _root_.w581521.w209888.v261831.le (h : v261831 D y U t E x 𝔱 δ) (l : E ≤ E') : v261831 D y U t E' x 𝔱 δ :=
  ⟨h.tor, ⟨h.reg.1, h.reg.2.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.reg.2.2⟩, h.sub⟩
theorem w158629 (c : D.w481399 𝔱 = 𝔱) {z} (u : z ∈ w398963 𝔱) : ∀ a ∈ 𝔱, w776185 D z a := fun a v =>
  w796401.1 (c.symm ▸ w663332 v : w729349 a ∈ w398963 (D.w481399 𝔱)) z u
theorem _root_.w581521.w209888.v261831.v939934 (w497427 : F.w973823) (h : v261831 D y U t E x 𝔱 δ) : ∀ z ∈ D.X, W.w039537 δ z = z ↔ z = x := by
  have a : ∀ z, W.w039537 δ z = z ↔ z ∈ w398963 𝔱 := fun z => ⟨fun e => w990276.2 fun φ => (h.tor.2.2 _).2 ((w717446 φ δ z).symm.trans
    (congrArg _ e)), fun u => (w934931 (W := LinearMap.eqLocus (w343542 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (w506176 δ b).trans (congrArg w729349 ((h.tor.2.2 b).1 v))) u⟩
  have b : ∀ z ∈ w398963 𝔱, w234091.w290982 D 𝔱 0 z := fun z u => ⟨w342578 ▸ zero_mem _, fun c v _ => w158629 h.tor.2.1 u c v⟩
  exact fun z u => (a z).trans ⟨fun v => w006108.w224287 w497427 (w115923 h.tor.1) ⟨u, sub_mem v h.tor.1.2.2⟩ (b z v) (b x h.tor.1.2.2),
    fun e => e ▸ h.tor.1.2.2⟩
theorem w150450 {q : ℕ} (h : q.Coprime 3) (B : ℕ) : ∃ M₀, 0 < M₀ ∧ 3 ∣ M₀ ∧ M₀.Coprime q ∧ ∀ M ≤ B, 0 < M → M.Coprime q → M ^ 3 ∣ M₀ :=
  ⟨3 * ∏ M ∈ (Finset.Icc 1 B).filter (·.Coprime q), M ^ 3, Nat.mul_pos three_pos (Finset.prod_pos fun _ u =>
    pow_pos (Finset.mem_Icc.1 (Finset.mem_filter.1 u).1).1 3), dvd_mul_right _ _, h.symm.mul_left (Nat.Coprime.prod_left fun _ u =>
      (Finset.mem_filter.1 u).2.pow_left 3), fun _ a b c => (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨b, a⟩, c⟩)).mul_left 3⟩

theorem w595406 (f1 : w230523.w459039) (lv : F.w249175) (w497427 : F.w973823) (w485162 : F.w814132) (c2 : F.w171972) (m0 : v132643) (w748634 : w276988) (t1 : w700457) (w753228 : w706953)
    (w317680 : w001289) (S : w911996) : w378878 S := by
  intro iso w620783 core w232229 D U₀ D' w804857 s1 cr s2
  obtain ⟨n, core⟩ := core D D' cr
  obtain ⟨w879939, w232229⟩ := w232229 D cr n
  obtain ⟨w151872, iso⟩ := iso D cr
  obtain ⟨c, core⟩ := core ((2 * w151872 + 4) * w879939)
  obtain ⟨w593578, w620783⟩ := w620783 (n + 1) D U₀ D' w804857 s1 cr s2
  haveI : NumberField (⊥ : w870640) := ⟨⟩
  obtain ⟨c₁, w747348⟩ : w497977 fun W => (3 * (W + (NumberField.discr (⊥ : w870640)).natAbs)) ^ w593578 := by pb
  obtain ⟨c₂, w583709⟩ : w497977 fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ w593578 := by pb
  obtain ⟨c₃, w462446⟩ : w497977 fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂ := by pb
  obtain ⟨c₄, w810668⟩ : w497977 fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃ := by pb
  refine ⟨2 * c₄, fun y hy y' hy' k η U U' t B β e e' ψ w674330 h1 w399631 h2 gp ex w807418 w731930 w265582 => ?_⟩
  specialize w620783 y hy y' hy' k η U U' t B β e e' ψ w674330 h1 w399631 h2 gp ex w807418 w731930 w265582
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have w838305 : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at w620783 ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at w620783 x0 w838305
  have w236842 : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ w593578 → a ≤ (3 * W') ^ w593578 := fun d r W W' a w247127 w187560 w850106 w392929 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at w187560 w850106 w392929 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) w593578).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : w508236 D.n} {σ u}, (∀ a ∈ V, w776185 D z a) → (S.C D).w180751 σ z z u → w570455 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ w599269 ψ q N := fun W r w247127 w187560 w575353 w080042 => by
    obtain ⟨w850106, w392929, w705478, w231367⟩ := x0 W w247127
    obtain ⟨p, v, E₁, P, p1, p2, w042049⟩ := w620783 ⊥ r (by simp) w575353
    replace p2 := (w236842 _ r W _ (p + E₁) w247127 le_self_add le_add_self (w187560.trans le_self_add) (by exact_mod_cast p2)).trans (w747348 W w705478)
    obtain ⟨K, _, w456038, w475049⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.w336717.1, gp.w336717.2.imp fun _ u => ⟨u.1.trans w392929, u.2⟩⟩, gp.w524655.1,
      fun i => (gp.w524655.2.1 i).trans (Int.ofNat_le.2 w392929), gp.w524655.2.2⟩ ex (w807418.imp fun _ u => ⟨u.1.trans w392929, u.2⟩) w731930
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, w087246, w105579, w358612, -⟩ := w042049 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right w080042).symm⟩
    have w303567 := (w475049 p E₁ x 𝔱 δ v.hp.1 w087246 w105579 w358612).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', w182631, w682313, w734003⟩ := w620783 K (r * p) (w456038.trans n.le_succ) (Nat.mul_pos w575353 v.hp.1.pos)
    replace w682313 := (w236842 _ _ W _ (p' + E₂) w247127 le_add_self (w303567.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul w187560
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast w682313)).trans (w583709 W w705478)
    have w915672 := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 w182631).coprime_mul_right_right
    have ne : p ≠ p' := fun e => w182631 (e ▸ dvd_mul_left p r)
    have w110838 := isLeast_csInf (s := {N | w599269 ψ (p * p') N}) (w392876 w485162 gp.w336717.1.1 ex.1 w731930 _)
    generalize sInf {N | w599269 ψ (p * p') N} = N at w110838
    obtain ⟨M₀, m1, w066881, w894543, w258653⟩ := w150450 (w915672.coprime_dvd_right w080042) (N ^ c)
    obtain ⟨x, 𝔱, δ, w087246, w105579, w358612, -, w862949, -⟩ := w042049 M₀ ⟨m1, w066881, w894543.coprime_mul_right_right⟩
    obtain ⟨x', w123008, δ', -, w343697, w330112, w622047, -, w092675⟩ := w734003 M₀ ⟨m1, w066881, w894543.coprime_mul_left_right⟩
    replace w105579 := w105579.le (E' := E₁ + E₂) le_self_add
    replace w343697 := w343697.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, w915672, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans w682313))) (w462446 W w705478), w110838.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795⟩ := (w475049 p _ x 𝔱 δ v.hp.1 w087246 w105579
      (w358612.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' w123008 δ' N v'.hp.1 ne (w915672.coprime_dvd_right w080042) w343697
        (w330112.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) w622047 w110838
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have w223984 : ∀ a i, a ≤ Y ^ i → i ≤ 2 * w151872 + 4 → (a : ℝ) ≤ Y ^ (2 * w151872 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x w141602 δ}, v261831 D y U t (E₁ + E₂) x w141602 δ → w141602 = 𝔱 ∨ w141602 = w123008 → ∃ k' : w870640, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (w151872 + 1) ∧ ∀ k'' : w870640, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * w151872 + 4) →
          w806778 S M 𝒢 k'' (Y ^ (2 * w151872 + 4)) x := fun T o => by
      obtain ⟨N', n1, w570428⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 w570428 T.tor.1.1 (T.v939934 w497427)
      have w560602 := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) w151872
      obtain ⟨k', w531508, w142267, a7⟩ := w646030 S f1 lv c2 m0 w748634 w317680 a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => w029795 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (w158629 T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (w158629 T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', w531508, w142267.trans (Nat.mul_le_mul_right Y (a2.trans w560602)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast w223984 _ _ w560602 (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp w105579 (.inl rfl)
    obtain ⟨k₂, _, a3, w560602⟩ := sp w343697 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 w748634 w317680 w399631
    obtain ⟨k₃, _, w531508, w142267⟩ := w646030 S f1 lv c2 m0 w748634 w317680 w674330 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => w029795 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨w753228 D _ _ _ _ U (m g) gp.w336717.1.1, fx (fun a u => gp.w524655.1.2 a u.1 ((w605519 _ _).trans (neg_eq_zero.2 u.2))) (m g),
        w265582 _ _ _ (w183225.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := w223984 _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (w531508.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have w955566 := w223984 Y 1 (pow_one Y).ge (by omega)
    have w595379 := w258653 M w969539 g1.2.2.1.1 w731638
    obtain ⟨f1, f2, w207706, w816711, w337210, w182488, ι, Y', w544219, w075745, w769193⟩ := g1
    have := w232229 D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, w207706, w816711.trans w955566, w337210.trans w955566, w182488.trans w955566, ι, Y', w544219,
      w075745.trans w955566, w769193⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (w142267 _ _ inferInstance le_sup_right
        (w231367.trans (w223984 W 1 (by rw [pow_one]; omega) (by omega))) a7) (w560602 _ inferInstance (le_sup_right.trans le_sup_left) a7) ne w731638
      (by exact_mod_cast w223984 (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (w405602 w862949 le_self_add w595379)
      (w405602 w092675 le_add_self w595379) w002667 w817409
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) w393090.not_ge
  obtain ⟨W, w247127, w187560, w850106⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans w838305)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (w838305.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, w087246, w105579, w358612, j, w862949⟩ := pair W 3 w247127 w187560 three_pos dvd_rfl
  obtain ⟨q', N', w343697, w330112, w622047, j', w092675⟩ := pair (3 * W ^ c₃ + W) (3 * q) (w247127.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at w087246)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (w343697.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos w358612 w622047, 0, fun i l => ?_⟩, ?_⟩
  · convert ((w092675 i l).smul (a * N)).add ((w862949 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg w850106 c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans w105579) (le_self_add.trans w330112)).trans (w810668 W (by omega))

end w581521.w209888.R
