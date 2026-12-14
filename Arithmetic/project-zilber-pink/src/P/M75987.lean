import P.M13989
import P.M17415
import P.M11423
import P.M66587

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Complex w581521.Lie w581521.L w581521.Top w581521.Top.U w581521.LT.M.v208099
open scoped ComplexOrder
variable {n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : w559729} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem w044662 (P : w290982 L J E A ⊤) (w513829 : J ∈ w715738 L) (cm : w296332 E) (w085426 : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ R : v208099 L J E s,
      (∀ x, R.ρ x = 0 ↔ ∀ i, w059037 L ℂ x (P.e i) = 0 ∧ w059037 L ℂ x (P.f i) = 0) ∧
        ∀ M, (∀ x, M * R.ρ x = R.ρ x * M) → ∃ w : ℂ, M = w • 1 := by
  have : LieAlgebra.IsKilling ℂ (G L) := w881889 L ℂ w513829
  obtain ⟨ϖ, ⟨w579066, w⟩, w731930⟩ := w085426
  have d := w771953 P.w133764.1
  have t := P.w133764.1.two
  obtain ⟨s, a, w785338, w236842⟩ := w679632 d w
  have r' := w280824 t P.w133764.1.neg w785338 w236842
  have top := w369169.top P w513829 cm
  obtain ⟨sf, w072722⟩ : _ ∧ v667774 (L := G L) A P.e P.f := w369169.w072722 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := w072722.v416055 d t ne r' w094302 top
  have o := (a 0).2 .z
  have ne' : ∀ i, w842049 s i ≠ 0 := fun i => (P.w133764.1.con {i | w842049 s i ≠ 0} ((Function.ne_iff.1 w579066).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (w913999 t w785338 w236842 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have w597002 : ∀ i p q, w842049 s i p q ∈ E := fun i p q => by rw [w842049, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have w480093 : ∀ M, (∀ x, M * ρ x = ρ x * M) → ∃ w : ℂ, M = w • 1 := fun M u => by
    obtain ⟨e, k⟩ := w455604 d t w785338 w236842 (M := M) fun i => ⟨by rw [← (val i).1]; exact u _, by rw [← (val i).2]; exact u _⟩
    have y : ∀ m (b : w038703 A ϖ m), M.diag ⟨m, (a m).2 b⟩ = M.diag ⟨0, o⟩ := fun m b => by
      induction b with
      | z => rfl
      | s m i b ih => exact (k ⟨m, (a m).2 b⟩ i).trans ih
    exact ⟨M.diag ⟨0, o⟩, e.trans ((congrArg diagonal (funext fun m : s => y m ((a m).1 m.2))).trans (smul_one_eq_diagonal _).symm)⟩
  refine ⟨s, ⟨0, o⟩, ⟨ρ, _, lie, w112052 (L := G L) top lie val z, w348291 ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (w597002 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (w597002 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (w369169.w879939 P cm i))) _, ?_⟩, w313531 (w628957 L) w457624 w533836 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => w128633 w513829 (ext_of_mulVec_single fun l => (w369169.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, fun x => ⟨v569334 (L := G L) top lie val w072722 r' d t ne ne', z x⟩, w480093⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [w059037, v511422, u, v, w611040, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : w295602 n ℂ) := congrArg (fun w : w295602 n ℂ => σ ∘ w)
      (v569334 (L := G L) top lie val w072722 r' d t ne ne' (b σ.symm) i).1
    rwa [w059512, w445960, v356608] at this
  obtain ⟨q, hq⟩ := v930599 (L := G L) (x := σ.symm ∘ v337716 J) lie val z w072722 d (w913999 t w785338 w236842) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(w223442 (P.w375690 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (w223442 (w369169.v229546 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := w552020 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (w731930 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (w369169.v458770 P w513829 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((w369169.w072722 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, v431237, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem v208099.w344888 (R : v208099 L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ R' : v208099 L J E τ, ∀ x, R'.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o ∧ (R'.ρ x = 0 ↔ R.ρ x = 0) := by
  obtain ⟨Φ, d, a, b, c⟩ := w502347 (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.w536605 k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, fun x => ⟨d _, a _, fun u => (congrArg Φ u).trans (map_zero Φ)⟩⟩
  · have := congrArg Φ (R.w313531 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.w375690 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem w587341 (R : v208099 L J E (Fin (r + 1))) {e : Fin r → w295602 n ℂ} (h : ∀ i, R.ρ (e i) = single i.castSucc i.succ 1 ∧ e i ∈ R.w662836)
    {B} (t : trace B = 0) : ∃ x ∈ R.w662836, R.ρ x = B := w237233 (R.w662836.map R.ρ) (by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
  exact ⟨_, w501978 v x, R.lie x y⟩) (fun i => ⟨⟨_, (h i).2, (h i).1⟩, _, R.w662836.smul_mem (-R.h i.succ / R.h i.castSucc)
    (w334921 (h i).2), Matrix.ext fun p q => mul_left_cancel₀ (R.v750528 p) (by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, R.v940888, (h i).1, single_apply, single_apply,
        if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, star_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ (R.v750528 _), neg_neg, mul_one]
      · simp)⟩) t
theorem w421852 : w975152.w948085 := fun D E _ _ P cm z w085426 => by
  obtain ⟨s, a, R₀, w595371, w480093⟩ := w044662 P D.mem cm w085426
  have := a.card_pos
  have := a.to_subtype
  obtain ⟨R, c⟩ := R₀.w344888 (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, w747348, -, w583709, P', w462446, R', -, k, -, e⟩ := R.w592866 cm (by omega) z
  have q : ∀ b, ad D'.L ℂ b * w975152.v083616 α = 0 ↔ ∀ x, ad D'.L ℂ b *ᵥ w246276 ℂ α *ᵥ x = 0 := fun b => ext_iff_mulVec.trans
    (forall_congr' fun x => by rw [zero_mulVec, ← mulVec_mulVec]; rfl)
  have q' : ∀ (σ : ℂ ≃+* ℂ) b, ad D'.L ℂ b * w975152.v083616 α = 0 → ad D'.L ℂ (σ ∘ b) * w975152.v083616 α = 0 := fun σ b u => (q _).2 fun x => by
    rw [← w445960 σ x, ← v458770, ← w059512, (q b).1 u, v356608]
  refine ⟨D', α, w747348, w583709, ⟨⟨1, fun _ => _, fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨w462446.1, w722946.1, by omega, w462446.2⟩⟩⟩, w598852 P' D'.mem, fun σ =>
    ⟨LinearMap.ker (R'.v132842 σ), fun x y u => (R'.w265721 σ x y).trans (by rw [LinearMap.mem_ker.1 u, mul_zero, zero_mul, sub_zero]),
    fun x => ?_⟩, fun x u v => R'.inj x fun σ => w349996 _ (fun x => (c x).1) w480093 (fun y => sub_eq_zero.1 ?_) (fun B t w => ?_) (R'.tr _)⟩
  · have y : ∀ w, w059037 D.L ℂ (σ.symm ∘ x) w = 0 ↔ w059037 D.L ℂ x (σ ∘ w) = 0 := fun w => ⟨fun u => by
      rw [w059037, ← w445960 σ x, ← w059512, show _ *ᵥ w = 0 from u, v356608], fun u => by rw [w059037, ← w229302 σ w, ← w059512, show _ *ᵥ σ ∘ w = 0 from u, v356608]⟩
    rw [LinearMap.mem_ker, w577540, show σ.symm ∘ (w975152.v083616 α *ᵥ x) = _ from v458770 σ.symm x, k]
    exact (σ.mapMatrix.map_eq_zero_iff.trans ((c _).2.trans (w595371 _))).trans (forall_congr' fun i => and_congr (y _) (y _))
  · rw [← k, ← R'.lie, (q _).1 (q' σ x u), map_zero]
  · obtain ⟨b, m, rfl⟩ := w587341 R' e t
    rw [← sub_eq_zero, ← R'.lie, ← w445960 σ b, ← w059512, show _ *ᵥ σ.symm ∘ b = 0 from v _ (q' _ b ((q b).2 fun y => ?_)), v356608, map_zero]
    rw [w605519, neg_eq_zero]
    exact w382983 cm (w501978 m _) (zero_mem _) (by rw [R'.lie, k, w, sub_self, map_zero])
end w581521.LT.M
