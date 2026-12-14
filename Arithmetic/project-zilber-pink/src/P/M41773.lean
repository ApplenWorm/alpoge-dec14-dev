import P.M77101
import P.M45664

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex w581521.L w581521.LT w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module w581521.w234091 w581521.w209888.R
open w926680 (w871141)
open NormedSpace (exp)
variable {S : w911996} {D : w063846} {k : w870640} {y : w295602 D.n ℝ} {U V W : w508236 D.n} {e : w427199 D.n ℂ}
theorem w433644 (c2 : F.w171972) (m0 : v132643) (w748634 : w276988) : w551677 := fun D C k y M h p => by
  obtain ⟨k₂, f, q⟩ := R.w955998 w229411 c2 m0 w748634 h (Nat.mul_pos three_pos p) (dvd_mul_right 3 M)
  have := h.2.1
  exact ⟨k ⊔ k₂, le_sup_left, E7.w445133 h le_sup_left inferInstance, fun u ⟨σ, a, b⟩ => w917721 ((C.wf _ _ _ _ b).2.2.2.1 _ _
    (Nat.mul_pos three_pos p) (dvd_mul_left M 3)) (w825642 (dvd_mul_left M 3) (q σ (w183225.2 fun z w => a z (le_sup_right (a := k) w)) u b))⟩
theorem pull {K : Type} [Field K] (f : ℂ →+* K) (N : w579530 D.n K) : ∃ M : w579530 D.n ℂ, ∀ v, v ∈ M ↔ f ∘ v ∈ N :=
  ⟨N.comap (⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩ : w295602 D.n ℂ →ₛₗ[f] w295602 D.n K),
    fun _ => .rfl⟩
theorem w133299 (h : ∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ W) : ∀ a ∈ v015092 (v657442 D V), ∀ b ∈ v015092 (v657442 D U), w059037 D.L a b ∈ v015092 (v657442 D W) :=
  w190160 fun a u b v => by
    rw [w605519]
    exact neg_mem (w947396 (fun a u => by rw [w605519]; exact neg_mem (w947396 (fun b v => w510716 (h a u b v)) b v)) a u)
theorem w708692 {X : w427199 D.n ℂ} (c : X ∈ v325187 D.L ℂ) : ∀ a ∈ v015092 (v657442 D U), X *ᵥ a ∈ v015092 (v657442 D U) := w224272 (fun _ w => w302763 w) c
theorem v551651 (ty : w101737) (w481204 : w775030) (ex : w767836 D U y) (s : w496833 D.L (v015092 (v657442 D U))) (h : w609625 D.L (v015092 (v657442 D U)) e) {M : w579530 D.n ℂ}
    (n : ∀ a ∈ M, ∀ b ∈ v015092 (v657442 D U), w059037 D.L a b ∈ v015092 (v657442 D U)) (o : ∀ b, e *ᵥ b ∈ M.map e.mulVecLin)
    (c : ∀ X ∈ v325187 D.L ℂ, ∀ a ∈ M, X *ᵥ a ∈ M) (t : ∀ σ : ℂ ≃+* ℂ, ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (v015092 (D.v804134 y) : Set _)),
      Lie.v298013 D.L g ∧ ∀ a ∈ M, w059037 D.L (σ ∘ (g *ᵥ (-I • v337716 y))) a ∈ M) : ∃ x ∈ M, e *ᵥ x = x ∧ x ≠ 0 := by
  obtain ⟨w093127, ty⟩ := ty D U y ex
  obtain ⟨V, x, 𝔱, v1, v2, v3, w490815, w269817, v6⟩ := w481204 D _ y (w345817 ex.1.1) w093127
  obtain ⟨-, ε, σ, _, ν, i, -, w942649, -, rfl, -, -, -, -, d, -⟩ := ty e V x 𝔱 (w887058.2 h) v1 v2 v3 w490815 w269817 v6
  replace w942649 : ε ∈ v325187 D.L ℂ := (Submodule.span_le (p := Subalgebra.toSubmodule (v325187 D.L ℂ))).2
    (Set.image_subset_iff.2 fun _ w => w413334 (w327887.2 w)) w942649
  obtain ⟨g, g1, g2, w731638⟩ := t σ
  obtain ⟨Y, w590009, w916073⟩ := (w763171.w564908 D V y (w115923 v1) x).1 v3
  obtain ⟨G, w412269, cg, w507285⟩ : ∃ G, Lie.v298013 D.L G ∧ (∀ X ∈ ({e, ε} : Set _), ∀ v, G *ᵥ X *ᵥ v = X *ᵥ G *ᵥ v) ∧
      G *ᵥ (σ ∘ (-I • v337716 x)) = σ ∘ (g *ᵥ (-I • v337716 y)) := by
    have w140793 := mul_eq_one_comm.1 (w755093 (ad D.L ℝ Y))
    rw [← w846479] at w140793
    refine ⟨(g * (exp (ad D.L ℝ (-Y))).map ofReal).map σ, w882432 σ.toRingHom ((w265755 D.L).mul_mem g2 (w882432 ofRealHom
      ⟨.of_mul_eq_one _ w140793, w206903 _⟩)), fun X u => w560509 σ fun v => ?_, by
        rw [← w768982, ← mulVec_mulVec, mulVec_smul _ _ (v337716 x), ← w801708, w916073, mulVec_mulVec y, w140793, one_mulVec]⟩
    have q : ∀ a ∈ v015092 V, Commute (X.map σ.symm) (ad D.L ℂ a) := fun a w => by
      rcases u with rfl | rfl
      · exact ext_iff_mulVec.2 fun z => (mulVec_mulVec _ _ _).symm.trans (((h.map σ.symm fun τ _ => w400170 τ).v473848 s
          (w190160 v2 a w) z).trans (mulVec_mulVec _ _ _))
      · exact w327887.1 (w931455 σ.symm.toRingHom w942649) a
    have r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute g1 fun _ ⟨a, w, z⟩ => z ▸ q a (w819045 (w731507 v1) w)).mul_right
      (w464404 (w108612 (L := D.L) (-Y) ▸ (q _ (w318149 (neg_mem w590009))).eq))
    rw [show X = (X.map σ.symm).map σ from Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm, ← w768982, ← w768982, ← w768982, ← w768982,
      mulVec_mulVec, ← r.eq, mulVec_mulVec]
  have w583643 := mulVec_injective_iff_isUnit.2 w412269.1
  have ce := cg e (.inl rfl)
  obtain ⟨m1, w066881⟩ := w375690 w490815.1 w490815.2.2 σ
  generalize σ ∘ (-I • v337716 x) = μ at d w507285 m1 w066881
  have ii : ∀ v, ε *ᵥ ε *ᵥ v = ε *ᵥ v := fun v => by rw [mulVec_mulVec, i]
  refine (w784452 (W := M.comap G.mulVecLin) (fun v => ?_) (h.v473848 s fun b u => ?_) (fun v u => ?_) (fun v u => ?_) (fun b => ?_) d).elim
    fun x ⟨x1, w838305, w862646⟩ => ⟨G *ᵥ x, x1, (ce x).symm.trans (congrArg _ w838305), fun z => w862646 (w583643 (z.trans (mulVec_zero G).symm))⟩
  · simp only [w112261 w942649, ← mulVec_mulVec, ← w845727 w942649, ii]
    exact congrArg _ (w066881 v)
  · rw [w059037, w112261 w942649, ← mulVec_mulVec]
    exact w708692 w942649 _ (w190160 v2 μ (w819045 v6 m1) b u)
  · rw [Submodule.mem_comap, mulVecLin_apply, w954675.w059037 w412269.2, cg ε (.inr rfl), w507285, w112261 w942649, ← mulVec_mulVec]
    exact c ε w942649 _ (w731638 _ u)
  · refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun w => w583643 (show G *ᵥ ad D.L ℂ a *ᵥ _ = G *ᵥ 0 from ?_)
    rw [w954675.w059037 w412269.2, w605519, mulVec_sub, ce, w550753, sub_mulVec, mulVec_zero, neg_eq_zero, sub_eq_zero]
    exact h.v089970 s (n _ u) ((ce a).symm.trans (congrArg _ ((w202096 h.id).1 w)))
  · obtain ⟨a, u, r⟩ := o (G *ᵥ b)
    have q : G *ᵥ G⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, (v449048 w412269).1, one_mulVec]
    exact ⟨G⁻¹ *ᵥ a, Submodule.mem_comap.2 (Set.mem_of_eq_of_mem q u), w583643 ((ce _).trans (((congrArg _ q).trans r).trans (ce b).symm))⟩
set_option maxHeartbeats 800000 in
theorem w995620 (w485162 : F.w814132) (on : w174642.w242089) (w338389 : w365847) (t1 : w700457) (w317680 : w001289) (w748634 : w276988) (w481204 : w775030) (X : w209888.Ext S) (ty : w101737) (w553964 : w938007)
    (w797567 : w058947) (w460362 : w416405 S) (w919495 : (S.C D).w231743 k y) (ex : w767836 D U y) (w544947 : w988684 D y U) (l : ℕ) [Fact l.Prime] :
    ∀ x ∈ U, w972854 ℚ_[l] x ∈ v056009 l (S.C D) k y := by
  obtain ⟨D₁, φ, w168457, w510753, H⟩ := w439201 (l := l) on w338389 w748634 w797567 w460362 X w553964 ex w544947 w919495
  obtain ⟨σ₀⟩ := w628956.w332316 l
  obtain ⟨𝔏, w827020⟩ := pull σ₀.toRingHom (w265582 l k y (S.C D))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[l] →+* ℂ, ∀ a : w295602 D.n ℚ_[l], σ₀.toRingHom ∘ κ ∘ a = w075445 l ∘ a :=
    ⟨σ₀.symm.toRingHom.comp (w075445 l), fun a => funext fun _ => σ₀.apply_symm_apply _⟩
  have s := w569572 w485162 ex.1
  have am := w958473 w919495.1
  have lb : ∀ a ∈ 𝔏, ∀ b ∈ 𝔏, w059037 D.L a b ∈ 𝔏 := fun a u b v => (w827020 _).2 (by
    rw [w101144, w600122]; exact E7.w842896.1 (w856952 w317680 ((w827020 a).1 u)) _ ((w827020 b).1 v))
  have dl : D.w107538 (D.v804134 y) ≤ D.v804134 y := Submodule.span_le.2 fun _ ⟨a, u, b, v, r⟩ => r ▸ am.2.1 a u b v
  have n := w133299 fun a u => w215466.1 (w731507 (w072501 ex.1.1) (dl u : a ∈ _))
  obtain ⟨T, -, T1, w074002⟩ := s.v989340
  refine fun x u => w638625 (B := w564480 l) (Set.mem_of_eq_of_mem ((w055028 (w075445 l) x).trans (w055028 σ₀.toRingHom x).symm) ((w827020 _).1 ?_))
  rw [← w448995, ← w074002 _ (R.w451526 (w510716 u))]
  refine sum_mem fun e m => ?_
  have h := (T1 e).1 m
  have w737203 : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ v015092 (w568142 D (D.v804134 y) (D.v804134 y) ⊓ D.w481399 (D.w481399 (D.v804134 y))) ⊓ w831843 D.L (v015092 (v657442 D U))).map e.mulVecLin :=
    w069986 s h w168457 w510753 κ (P := fun a₁ => ∃ g ∈ w611110 l (S.C D) k y, ∃ a, w435135 D.L g a ∧ ad D.L ℚ_[l] a * w246276 ℚ_[l] φ = w246276 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁)
      (fun V p => H V fun ω w g m a a₁ q r => p ω w a₁ ⟨g, m, a, q, r⟩) fun a₁ ⟨g, m, a, q, r⟩ => by
        have r' := congrArg (·.map κ) r
        simp only [Matrix.map_mul, w600122, w263182] at r'
        have z : ∀ b ∈ v015092 (v657442 D U), w059037 D.L (κ ∘ a - w246276 ℂ φ *ᵥ (κ ∘ a₁)) b = 0 := w210872 (V := ⊥) fun b v => w621389
          (V := LinearMap.ker (ad D.L ℂ (κ ∘ a - w246276 ℂ φ *ᵥ (κ ∘ a₁))).mulVecLin) (by
            rintro _ ⟨ω, w, c, v, rfl⟩
            obtain ⟨c, rfl⟩ := w510753.ge v
            rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← w172034, ← w845727 (w413334 (w327887.2 w)), ← w172034,
              mulVec_mulVec (w972854 ℂ c), w550753, Matrix.sub_mul, r', w168457.v508012 ℂ, sub_self, zero_mulVec, mulVec_zero]) b v
        have f : w246276 ℂ φ *ᵥ (κ ∘ a₁) ∈ v015092 (v657442 D U) := w887737 (V := (v015092 (v657442 D U)).comap (w246276 ℂ φ).mulVecLin) (fun v => by
          rw [Submodule.mem_comap, mulVecLin_apply, w172034, ← w448995]; exact R.w451526 (w510716 (w510753.le ⟨v, rfl⟩))) _
        refine ⟨κ ∘ a, ⟨⟨(w827020 _).2 (hκ a ▸ w437364 (lie_mem' m q)), w510523 t1 X.w265582.2.2.2.2.1 w919495.1 m q κ⟩, E7.w842896.2 fun b v => ?_⟩,
          sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.v253188 fun b => (h.w537118 _ b).trans (s.w443008 _ (fun c v => by
            rw [w059037, w605519, show _ *ᵥ c = 0 from z c v, neg_zero]) _ (h.le b))))⟩
        have := z b v
        rw [w059037, w550753, sub_mulVec, sub_eq_zero] at this
        exact this ▸ s.sub _ f b v
  have o₁ : ∀ b b', e *ᵥ b' = b' → w059037 D.L (e *ᵥ b) b' ∈ (𝔏 ⊓ v015092 (v657442 D (D.w107538 (D.v804134 y)))).map e.mulVecLin := fun b b' v => by
    obtain ⟨a, p, q⟩ := w737203 b
    obtain ⟨a', p', q'⟩ := w737203 b'
    exact ⟨_, ⟨lb a p.1.1 a' p'.1.1, w190160 (w622517 (w115923 am)) a p.1.2 a' p'.1.2⟩, (h.hom s (E7.w842896.1 p.2) a').trans
      (congrArg₂ _ q (q'.trans v))⟩
  have o : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ v015092 (v657442 D (D.w107538 (D.v804134 y)))).map e.mulVecLin := by
    obtain ⟨x, x1, w838305⟩ := h.ex
    obtain ⟨b, p⟩ := not_forall.1 fun z => w838305 (h.w382957 s x1 z)
    obtain ⟨p, q⟩ := Classical.not_imp.1 p
    exact h.min _ (fun a u b _ v => h.v089970 s (s.sub a u) v ▸ o₁ a b v) _ (p ▸ o₁ b x x1) (h.w001567 b (p ▸ h.le b) x x1) q
  obtain ⟨z, w617143, w020316, w209388⟩ : ∃ x ∈ 𝔏 ⊓ v015092 (v657442 D (D.w107538 (D.v804134 y))), e *ᵥ x = x ∧ x ≠ 0 := v551651 ty w481204 ex s h (fun a u => n a u.2) o
    (fun Y c a u => ⟨(w827020 _).2 (by rw [w101144]; exact w479939 (w931455 _ c) _ ((w827020 a).1 u.1)), w708692 c a u.2⟩) fun σ => by
      obtain ⟨r, Z, b, w512847, q, -, H⟩ := w256465 X.w265582.2.2.2.1 w919495 (σ.trans σ₀)
      have m := w497045 (P := (Algebra.adjoin ℂ (ad D.L ℂ '' (v015092 (D.v804134 y) : Set _))).toSubsemiring.toSubmonoid) (fun i => (w512847 i).2)
        fun i _ => by
          have : ad D.L ℂ (Z i) ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (v015092 (D.v804134 y) : Set _)) := Algebra.subset_adjoin
            ⟨_, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => w318149) (w512847 i).1, rfl⟩
          exact Subalgebra.add_mem _ (add_mem (one_mem _) this) (Subalgebra.smul_mem _ (pow_mem this 2) _)
      refine ⟨_, m, w497045 (P := w265755 D.L) (fun i => (w512847 i).2) fun _ a => a, fun a u => ⟨(w827020 _).2 ?_, w133299 (V := D.v804134 y) (W := D.w107538 (D.v804134 y))
        (fun a u b v => Submodule.subset_span (by exact ⟨a, u, b, dl v, rfl⟩)) _ (w819045 w510716 (w400170 σ (w990904 (Set.forall_mem_image.2 (w190160 am.2.1)) m _
          (Submodule.smul_mem _ _ (w318149 am.2.2))))) a u.2⟩⟩
      have := w165886 w317680 H ((w827020 a).1 u.1) (w035948 σ₀.toRingHom (w395428.2 (w101330.1 u.2)))
      rw [q] at this
      rw [w101144, w600122]
      exact this
  refine h.min 𝔏 (fun a u b v w => ?_) z w617143.1 w020316 w209388 _
  obtain ⟨a', p, q⟩ := o a
  rw [h.v089970 s (s.sub a u) w, ← q, mulVecLin_apply, ← h.v089970 s (n a' p.2) w]
  exact lb a' p.1 b v
theorem w136602 (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (on : w174642.w242089) (w338389 : w365847) (t1 : w700457) (w317680 : w001289) (w748634 : w276988) (w481204 : w775030) (S : w911996) :
    w877186 S := fun X ty w553964 w797567 w460362 D y k U w919495 ex l _ => by
  induction U using WellFoundedLT.induction with | _ U ih =>
  intro x u
  by_cases z : U = ⊥
  · rw [(Submodule.mem_bot ℚ).1 (z.le u)]
    exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_zero) (v056009 l (S.C D) k y).zero_mem
  obtain ⟨V, V', w544947, t, -, e, lt⟩ := split w924829 w497427 w485162 ex.1 ex.2.1 z
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (e.le u)
  exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_add _ _) ((v056009 l (S.C D) k y).add_mem (w995620 w485162 on w338389 t1 w317680 w748634 w481204 X ty w553964 w797567 w460362 w919495
    (w099896 ex w544947.1.1 (le_sup_left.trans e.ge)) w544947 l a p) (ih V' lt (w099896 ex t lt.le) b q))
end w581521.E7
