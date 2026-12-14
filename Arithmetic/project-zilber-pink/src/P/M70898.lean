import P.M97263
import P.M87149
import P.M74890
import P.M91952
import P.M19542

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Complex w581521.Lie w581521.L w581521.Top w581521.Top.U
variable {n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : w559729} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w596096 (F : w559729) [FiniteDimensional ℚ F] : Nonempty (w032377 F) := w537204 fun φ =>
  (w810138.F.w094303 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ.toRingHom
omit [Fintype ι] [DecidableEq ι] in
theorem w208015 (ρ : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x : w295602 n ℂ) : ρ x = ∑ k, x k • ρ (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul]
omit [Fintype ι] [DecidableEq ι] in
theorem w433610 (ρ : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) (x : w295602 n ℂ) :
    (ρ x).map σ = ∑ k, σ (x k) • (ρ (Pi.single k 1)).map σ := by
  rw [w208015 ρ x]; ext; simp [Matrix.sum_apply]
theorem w474876 {R : Type} [CommRing R] (i j k : Fin n) : (ad L R (Pi.single i 1) *ᵥ Pi.single j 1) k = L.c i k j := by
  simp [ad, Pi.single_apply, Matrix.sum_apply]
theorem v208099.w630281 (R : v208099 L J E ι) {c : w295602 n ℚ} (z : R.ρ (w972854 ℂ c) = 0) : c = 0 := funext fun k =>
  Rat.cast_eq_zero.1 (congrFun (R.inj _ fun σ => (congrArg R.ρ (funext fun _ => map_ratCast σ _)).trans z) k)
theorem v208099.v738330 (R : v208099 L J E ι) (cm : w296332 E) : ∃ g m, Nonempty (w174642.v748001 L J g m) := by
  have := cm.1
  obtain ⟨F, _, hF⟩ := w330254 E
  obtain ⟨K⟩ := w596096 F
  obtain ⟨g, ρ, z, t, a, b, c, d, e⟩ := M.v738330 K hF cm.2.2 (B := fun k => R.ρ (Pi.single k 1)) (y := J) cm.2.1 R.w536605
    (fun p => (hF _).2 (R.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using R.w313531 (Pi.single k 1)) fun σ => by
      simpa only [w433610 R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, v337716] using R.w375690 σ
  obtain ⟨τ, p, q⟩ := w508402 (e _ rfl).1 (e _ rfl).2
  exact ⟨g, _, ⟨⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u => congrFun (R.w630281 ((w208015 _ _).trans ((a c).1 u))),
    fun i j => (a _).2 i j (by rw [← R.lie, w208015]; simp only [w474876, Rat.cast_intCast]), b, c, d, p, q⟩⟩⟩
theorem w853173 (h : 0 ∈ w715738 L) : ∃ g m, Nonempty (w174642.v748001 L 0 g m) := by
  obtain ⟨z, T, a, b, c, d⟩ := w157588 (Q := -w825663 L ℚ) (by
    have := h.2
    rw [w611040, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [w825663])
  have s : ∀ x : w295602 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [w963047, w758509]
  refine ⟨n, 1, ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (w128633 h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => w827787 (by rw [← w343292, s]; simp only [w474876]), fun i => w991054 _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, w650301, neg_zero]), fun _ => rfl⟩, c, by simpa [w810138.w408147] using d⟩⟩⟩
  simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)

theorem w835020 (h : w661643 A) {l μ : Fin r → ℤ} (z : μ ≠ 0) (a : v033979 A l μ) : w301072 Aᵀ l := by
  have k := h.con {i | ∃ μ, v033979 A l μ ∧ μ i ≠ 0} ((Function.ne_iff.1 z).imp fun i b => ⟨μ, a, b⟩) fun i ⟨μ, a, b⟩ j c => by
    refine (_root_.em (μ j = 0)).elim (fun y => ⟨μ - Pi.single i (μ i) ᵥ* Aᵀ, fun m m' o o' => ?_, ?_⟩) fun y => ⟨μ, a, y⟩
    · rw [w851902]
      convert a _ _ (o.s m i) (o'.s m' i) using 2
      rw [mulVec_transpose, sub_vecMul]
      simp only [Pi.sub_apply, Pi.single_sub]; abel
    · obtain ⟨d, d1, d2⟩ := h.pos
      have := congrFun₂ d2.1 i j
      rw [conjTranspose_apply, star_trivial, mul_diagonal, mul_diagonal] at this
      simpa [y, b] using left_ne_zero_of_mul (this ▸ mul_ne_zero c (d1 j).ne')
  have q : ∀ j m', w038703 Aᵀ (Aᵀ j) m' → ∀ m, w038703 A l m → |(Pi.single j 1 - m') ⬝ᵥ (l - m ᵥ* A)| ≤ 1 := fun j m' o => by
    induction o with
    | z =>
      intro m o
      obtain ⟨μ, a, b⟩ := k.ge (Set.mem_univ j)
      have u := a _ _ o (o.s m j)
      have v := a _ _ (o.s m j) o
      rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at u
      rw [add_sub_cancel_left, single_dotProduct] at v
      rw [sub_zero, single_dotProduct, one_mul]
      exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs b)).trans ((abs_mul _ _).ge.trans (abs_le'.2 ⟨v, u⟩))
    | s m' i _ ih =>
      intro m o
      have := ih _ (o.s m i)
      rw [add_vecMul, ← sub_sub, w851902, sub_sub, mulVec_sub, mulVec_single_one, ← vecMul_transpose] at this
      exact this
  rintro _ ⟨j, m, o, rfl⟩
  simpa only [zero_vecMul, sub_zero] using q j m o 0 .z

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem w864067 (P : w290982 L J E A ⊤) (w513829 : J ∈ w715738 L) (cm : w296332 E) (z : J ≠ 0) {g m} (C : w174642.v748001 L J g m) :
    Ab A (Set.range P.μ) := by
  let φ : w810138.v460876 g ℚ →+* w810138.v460876 g ℂ := (Rat.castHom ℂ).mapMatrix
  obtain ⟨ρ, hρ⟩ : ∃ ρ : w295602 n ℂ →ₗ[ℂ] w810138.v460876 g ℂ, ∀ x, ρ x = ∑ k, x k • φ (C.ρ k) :=
    ⟨Fintype.linearCombination ℂ fun k => φ (C.ρ k), fun _ => rfl⟩
  have lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (ad L ℂ x *ᵥ y) := fun x y => by
    rw [hρ, hρ, hρ]
    refine (w357368 _ (fun i j => ?_) x y).symm
    rw [← map_mul, ← map_mul, ← map_sub, C.lie]
    ext; simp [φ, Matrix.sum_apply]
  have := cm.1
  obtain ⟨K⟩ := w596096 E
  have inj : ∀ x, ρ x = 0 → x = 0 := fun x q => K.inj (B := fun k (p : _ × _) => (C.ρ k p.1 p.2 : ℂ))
    (fun _ _ => SubfieldClass.ratCast_mem E _) (fun c u => funext (Fintype.linearIndependent_iff.1 C.ind c
      (Matrix.ext fun a b => by rw [Matrix.sum_apply]; exact_mod_cast u (a, b)))) fun t p => by
    simpa [hρ, φ, Matrix.sum_apply] using congrFun₂ q p.1 p.2
  have w072722 : ∀ σ : ℂ ≃+* ℂ, v667774 A (fun i => ρ (σ ∘ P.e i)) fun i => ρ (σ ∘ P.f i) := fun σ =>
    have r := (w369169.w072722 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.hf i j), fun i j d => by
      rw [lie, ← ρ.map_zero]; exact congrArg ρ (r.w160708 i j d)⟩
  have ne := fun σ i q => U.w369169.v164908 P σ i (inj _ q)
  obtain ⟨l, w702372, v, v0, q⟩ := (w072722 (RingEquiv.refl ℂ)).wt (V := Fin g ⊕ Fin g → ℂ) P.w133764.1.two (ne _) ⟨0, P.w133764.2⟩ fun q =>
    ne _ _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  obtain ⟨x, sq, w040329⟩ : ∃ x : w810138.v460876 g ℂ, x * x = -1 ∧ x = (2 : ℂ) • ρ (v337716 J) + ∑ k, (C.t k : ℂ) • φ (C.z k) := by
    obtain ⟨a, -, -, -, b⟩ := (w810138.w550940 g).1 _ C.mem
    refine ⟨ofRealHom.mapMatrix (w810138.w040329 C.τ₀), by rw [← map_mul, a, map_neg, map_one], ?_⟩
    rw [← (b _).1 C.w040329]
    ext; simp [hρ, φ, v337716, Matrix.sum_apply]
  have w273546 : ∀ (y : w295602 n ℂ) (c : ℂ), ad L ℂ (v337716 J) *ᵥ y = c • y → ⁅x, ρ y⁆ = (2 * c) • ρ y := fun y c u => by
    rw [w040329, add_lie, smul_lie, lie, u, map_smul, smul_smul, hρ y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Ring.lie_def (φ _), ← map_mul, (C.w481399 _).1, sub_self, smul_zero,
      Finset.sum_const_zero, add_zero]
  have w731930 : ∀ σ, v033979 A l (P.μ σ) := fun σ => by
    have a := fun i => And.intro ((w273546 _ _ (P.w375690 σ i)).trans (congrArg (· • _) (by ring : _ = P.μ σ i * (2 * I))))
      ((w273546 _ _ (w369169.v229546 P cm σ i)).trans (congrArg (· • _) (by ring : _ = -(P.μ σ i * (2 * I)))))
    obtain ⟨c, w⟩ := w600207.z (A := A) (l := l) (v := σ ∘ v) a (fun u => v0 (funext fun i => σ.map_eq_zero_iff.1 (congrFun u i)))
      fun j => by
        have u := q j
        rw [lie] at u ⊢
        rw [← w059512]
        refine funext fun i => show (_ *ᵥ _) i = _ from ?_
        have := congrArg σ (congrFun (show ρ (ad L ℂ (P.e j) *ᵥ P.f j) *ᵥ v = _ from u) i)
        generalize ad L ℂ (P.e j) *ᵥ P.f j = y at this ⊢
        simpa [hρ, φ, mulVec, dotProduct, Matrix.sum_apply] using this
    have k : ∀ m, w038703 A l m → w600207 (Fin g ⊕ Fin g → ℂ) x c A _ _ (P.μ σ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s (w072722 σ) P.w133764.1.two (ne σ) a i
    exact fun m m' o o' => (k m o).v224196 (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨σ, u⟩ := w653426 P w513829 z
  exact ⟨l, ⟨w702372, w835020 P.w133764.1 u (w731930 σ)⟩, Set.forall_mem_range.2 w731930⟩

theorem w010795 : w696546 := fun _ _ _ w513829 _ _ _ P cm => ⟨fun h => h.elim (fun e => by subst e; exact w853173 w513829) fun a =>
  let ⟨_, _, ⟨R⟩⟩ := rep P w513829 cm a; R.v738330 cm, fun ⟨_, _, ⟨C⟩⟩ => or_iff_not_imp_left.2 fun z => w864067 P w513829 cm z C⟩
end w581521.LT.M
