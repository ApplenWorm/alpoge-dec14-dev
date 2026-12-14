import P.M05280
import P.M63126

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Module w581521.L w581521.w234091 w581521.E w581521.LT w810138.w250134
open Top (w488272)
open w926680 (w871141 v782114)
variable {S : w911996} {D D' D'' : w063846} {U : w508236 D.n} {y : w295602 D.n ℝ}

variable (S U y) in
def v528738 (𝒰 : Set (w508236 D'.n)) (α : w271790 D D') (B : ℕ) : Prop := (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∧ ∃ W ∈ 𝒰, ∃ x ∈ w398963 W, ∃ k t,
  (S.C D').w231743 k x ∧ (S.C D').v489348 k x B ∧ finrank ℚ k ≤ B ∧ w997872 D' x (U.map α.mulVecLin) t B ∧ w379601 D D' U α y x
theorem w086941 (X : Ext S) (ty : w101737) (w456816 : w209483 S) (r1 : w588463 S) (w293067 : w883958) (w222901 : w112019) (lv : F.w249175) (w924829 : F.w311857) (w485162 : F.w814132)
    (w599009 : F.w997614) (fd : F.w298796) (w942729 : w481345) (p0 : w453409) (t1 : v999912) (w748634 : w276988) {α : w271790 D D'} {U₀} (h : D.Hom D' α) (s : w488272 D' U₀)
    (cr : v782114 D') (l : ∀ a, α *ᵥ a ∈ U₀) : ∃ (𝒰 : Set (w508236 D'.n)) (c : ℕ), 𝒰.Finite ∧ (∀ W ∈ 𝒰, w488272 D' W) ∧
      ∀ y k η U (Z B : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η → w767836 D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.w499190 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → v528738 S U y 𝒰 (w430843 γ * α) B := by
  have a0 : ∀ y ∈ D.X, D'.w668408 U₀ (w343542 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, w990276.2 fun φ => w717446 φ α y ▸ l _⟩
  obtain ⟨N₀, n0⟩ := (w924829 _ _ _ (w115923 (a0 _ (mem_connectedComponentIn D.mem)))).1
  obtain ⟨c₀, PP, c0, w293067⟩ := w293067 D'
  have fin : {W | w488272 D' W ∧ W ∈ ⋃ P ∈ PP, {U | D'.v699124 U N₀ ∧ ∃ y, D'.v035323 P c₀ y ∧ D'.w496948 U y}}.Finite :=
    (PP.finite_toSet.biUnion fun P _ => fd D' P c₀ N₀ c0).subset fun _ => And.right
  obtain ⟨c₁, hm⟩ := X.w996693.2.1 D D' α h
  obtain ⟨c₂, r1⟩ := w405995 fin fun W u => r1 D' W u.1
  obtain ⟨c₃, w153357⟩ := w405995 PP.finite_toSet fun P _ => w426479 w222901 w924829 w485162 w942729 p0 t1 D' P c0
  obtain ⟨c₄, w456816⟩ := w456816 D' cr
  obtain ⟨e₁, w747348⟩ : w497977 fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2 := by pb
  obtain ⟨c, w583709⟩ : w497977 fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃ := by pb
  refine ⟨_, c, fin, fun _ => And.left, fun y k η U Z B w674330 h1 ex z b => ?_⟩
  have w512593 := h1.1
  have w617143 : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace w747348 := w747348 Z (by omega)
  replace w583709 := (w583709 Z (by omega)).trans b
  beta_reduce at w747348 w583709
  obtain ⟨k₁, -, w456038, w475049, w303567⟩ := hm y k η w674330 h1
  replace w456038 := w456038.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans w617143))
  obtain ⟨γ, g1, P, g2, w731638⟩ := w293067 _ w475049.1
  refine ⟨γ, g1, fun i => ?_⟩
  have w109143 := (((lv D' 3).1 γ).1 g1).1
  have h' := w110854 h ((lv D' 3).2 γ w109143).2.2
  have i' : ∀ a ∈ U, (w430843 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← w002485 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := w182181 (U := U) h' w674330.1
  have e' := w.w336717 ex i' ((Submodule.map_mono ex.2.1).trans (w946055 h' w674330.1))
  rw [show w343542 (w430843 γ * α) *ᵥ y = v089970 γ (W.w039537 α y) by rw [w932100, ← mulVec_mulVec, v286093.w555126]; rfl] at w e'
  have o := (v286093.v159054 lv w599009 w109143 (w115923 (a0 y w674330.1))).1
  have m := v286093.w035153 (γ := γ) (a0 y w674330.1).2.2
  have u := And.intro (w973575 w109143 s o.2.1) (Set.mem_biUnion (t := fun P => {U | D'.v699124 U N₀ ∧ ∃ y, D'.v035323 P c₀ y ∧ D'.w496948 U y}) g2
    ⟨v286093.w497516 w109143 n0, _, w731638, o⟩)
  replace w303567 := w916077 g1 w475049.1 w731638.1 (w671160 (η' := (Z ^ c₁ : ℕ)) w303567 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace w475049 := (w748634 D' _ k₁ _ w475049).1 γ g1
  obtain ⟨c', w087246, w105579⟩ := r1 _ u
  obtain ⟨N, n1, w570428⟩ := w105579 _ m k₁ _ _ w475049 w303567 e'
  replace w570428 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast w570428).trans
    ((pow_le_pow (by omega) (by omega) w087246).trans ((le_self_add.trans le_self_add).trans w747348))
  obtain ⟨c'', w358612, w862949⟩ := w153357 P g2
  obtain ⟨t, x, x1, w838305, w862646, w023185⟩ := w862949 _ (U.map (w430843 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) w731638 m u.1.1 (w660168 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (w430843 γ) α⟩) e' ⟨N, w570428, n1⟩ ⟨N₀, by omega, v286093.w497516 w109143 n0⟩
  have w343697 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) w358612
  obtain ⟨k', -, w630743, w367541, w030712, -⟩ := w456816 _ k₁ _ _ t x _ w475049 w303567 (w232856 e'.1) (v481606 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (w140811.symm ▸ x1) (w140811.symm ▸ w862646.w524655.1) (w023185.trans (Int.ofNat_le.2 (w343697.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have w330112 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) w570428
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans w583709)
  have w622047 := w343697.trans (le_add_self.trans w583709)
  exact ⟨i', _, u, x, w838305, k', t, w367541, w671160 w030712 le_rfl w330112, Nat.cast_le.1 (w630743.trans w330112), ⟨⟨w862646.w336717.1, w862646.w336717.2.imp fun _ v =>
    ⟨v.1.trans w622047, v.2⟩⟩, w862646.w524655.1, fun j => (w862646.w524655.2.1 j).trans (Int.ofNat_le.2 w622047), w862646.w524655.2.2⟩,
    Matrix.one_mul (w430843 γ * α) ▸ w.comp (w412739 x1) fun a v => ⟨a, v, rfl⟩⟩
theorem v224196 (pa : w282952 S) (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (w130284 : w825489) (w159225 : w628073) (pc : w516496) {𝒰 𝒰'} (cr : v782114 D')
    (f : 𝒰.Finite) (f' : 𝒰'.Finite) (s : ∀ W ∈ 𝒰, w488272 D' W) (s' : ∀ W ∈ 𝒰', w488272 D'' W) : ∃ c : ℕ, ∀ U y (α : w271790 D D')
      (α' : w271790 D D'') B e e' (ψ : w892880 D''.n D'.n ℂ), 2 ≤ B → D.w496948 U y → v528738 S U y 𝒰 α B → v528738 S U y 𝒰' α' B →
      w609625 D'.L (v015092 (v657442 D' (U.map α.mulVecLin))) e → w609625 D''.L (v015092 (v657442 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ v015092 U, ψ *ᵥ w871141 α *ᵥ a = (e' * w871141 α') *ᵥ a) → w381785 (B ^ c) ψ := by
  obtain ⟨c, pa⟩ := w405995 (f.prod f') fun p u => pa D' p.1 D'' p.2 (s _ u.1) cr (s' _ u.2)
  refine ⟨4 * c, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, w560602, w531508⟩
    ⟨i', W', w', x', m', k₂, _, w747348, w583709, w462446, w810668, w623347⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa (W, W') ⟨w, w'⟩
  obtain ⟨β, d1, d2⟩ := w531508.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have w485701 := d2.comp w623347 (w660168 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := w747348.2.1
  obtain ⟨N, ⟨n1, j, w570428⟩, w074350⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (w445133 a1 le_sup_left inferInstance)
    (w671160 a2 le_sup_left le_rfl) (w445133 w747348 le_sup_right inferInstance) (w671160 w583709 le_sup_right le_rfl) w560602 w810668.w336717.1 w810668.w336717.2
    ⟨⟨w887058.2 h, w887058.2 h'⟩, ⟨le_antisymm (w660168 (w660168 fun a u => ⟨a, u, (d3 a u).symm⟩)) (w660168 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨w660168 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (w485701.2 a u).1⟩⟩, p1, fun a u => (w770441 (B := e' * w871141 (α' * β))
          (w660168 fun a u => by rw [← mulVec_mulVec, w342161, d3 a u, mulVecLin_apply, ← w342161, ← w342161, p2 _ (w451526 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => w712628 w207706 w924829 m0 k w130284 w159225 pc ⟨w560602.w336717.1.1, w485701⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 w462446)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast w074350).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using w570428 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
theorem w768470 (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (sp : w792789) {α : w271790 D D'} (h : D.Hom D' α) (m : w988684 D y U) :
    (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∨ ∀ a ∈ U, α *ᵥ a = 0 :=
  (Top.w782741.v714870 w924829 w497427 w485162 sp m (V := U ⊓ LinearMap.ker α.mulVecLin) inf_le_left fun a u b v => ⟨m.1.1.1.2.1 a u b v.1,
    (((w182181 h m.1.1.1.1).2 a u).1 b v.1).trans ((congrArg _ v.2).trans (mulVec_zero _))⟩).imp (fun e _ u v => e.le ⟨u, v⟩)
      fun e _ u => (e.ge u).2
theorem v602423 (X : Ext S) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (sp : w792789) (on : w174642.w242089) (D : w063846) : ∃ (ι : Type) (_ : Fintype ι)
    (E : ι → w063846) (α : ∀ j, w271790 D (E j)) (β : ∀ j, w271790 (E j) D), (∀ j, D.Hom (E j) (α j) ∧ v782114 (E j) ∧ ∃ U₀, w488272 (E j) U₀ ∧
      ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, w767836 D U y → w988684 D y U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a := by
  classical
  obtain ⟨m, F, π, d1, d2⟩ := X.w996693.2.2.2 D
  let p := fun j => ∃ g m, Nonempty (w174642.v748001 (F j).L (F j).y₀ g m)
  choose E ι _ e1 e2 w694113 using fun j : {j // ¬ p j} => X.w996693.1 (F j) ⟨(d1 j).2.1, (d1 j).1.2⟩ j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := ((LinearMap.pi fun j => (ι j * π j).mulVecLin).comp (V ⊓ ⨅ j : {j // p j},
    LinearMap.ker (π j).mulVecLin).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u => Subtype.ext
      (v1.disjoint.le_bot ⟨a.2.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 a.2.2 ⟨j, c⟩) fun c =>
        (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
          ((finrank_fin_fun ℚ).trans (w694113 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a.1 (ι ⟨j, c⟩) (π j)).trans (congrFun u ⟨j, c⟩)))⟩))
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => LinearMap.toMatrix' (((Submodule.subtype _).comp g).comp
    (LinearMap.single ℚ (fun j => w295602 (E j).n ℚ) j)), fun j => ⟨w110854 (d1 j).2.2.1 ⟨(w694113 j).2.2.1, (w694113 j).2.2.2.1⟩, e2 j, _, e1 j,
      fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex w544947 a u => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply _ (LinearMap.single ℚ _ _), LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single fun j => (ι j * π j) *ᵥ a]
  refine congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, (v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j =>
    (w768470 w924829 w497427 w485162 sp (d1 j).2.2.1 w544947).resolve_left (fun i => ?_) a u⟩)
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := w182181 (U := U) (d1 j).2.2.1 ex.1.1.1
  exact (w445198.1 ex).2.2 U le_rfl w544947.1.2 ex.1 (w.v331752 (U' := ⊤) i (fun _ _ => trivial) (w970353 on c w.1))

end w581521.w209888.R
