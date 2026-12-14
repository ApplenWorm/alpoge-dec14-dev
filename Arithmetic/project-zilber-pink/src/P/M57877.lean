import P.M62493
import P.M67528
import P.M77787
import P.M98012

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w300739
open Matrix w581521.L w581521.E.w590302 Finset IsUltrametricDist
open w209888 (w732326 w579530 w831843 w490593)
open w608183 (v921748 w779333 v080436)
open A (w791763 w645121 w051035 w317951 w312257 w550453 w344644 w147514 w835860 w240368 w198786)
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {a x : w295602 n ℚ_[l]} {g N N' : w427199 n ℚ_[l]} {r : ℝ} {J : w295602 n ℝ}

theorem v225854 {κ : ℚ_[l] →+* ℂ} (A : w427199 n ℚ_[l]) (x : w295602 n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := funext fun i => κ.map_mulVec A x i
theorem w601897 {κ : ℚ_[l] →+* ℂ} (x y : w295602 n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) :=
  (v225854 _ _).trans (congrArg (· *ᵥ _) (w600122 κ x))
theorem w910061 (κ : ℚ_[l] →+* ℂ) (P : w579530 n ℂ) (h : ∀ x : w295602 n ℚ_[l], κ ∘ x ∈ P) (y : w295602 n ℂ) : y ∈ P := by
  rw [pi_eq_sum_univ' y]
  refine sum_mem fun i _ => P.smul_mem _ (Set.mem_of_eq_of_mem (funext fun j => ?_) (h (Pi.single i 1)))
  simp [Pi.single_apply, apply_ite κ]
theorem v081207 {A B : w427199 n ℂ} (h : B ∈ Algebra.adjoin ℂ {A}) (μ : ℂ) : ∃ β : ℂ, ∀ x, A *ᵥ x = μ • x → B *ᵥ x = β • x := by
  induction h using Algebra.adjoin_induction with
  | mem B m => exact ⟨μ, m ▸ fun _ => id⟩
  | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
  | add B C _ _ u v => exact u.elim fun β u => v.elim fun γ v => ⟨β + γ, fun x e => by rw [add_mulVec, u x e, v x e, add_smul]⟩
  | mul B C _ _ u v => exact u.elim fun β u => v.elim fun γ v => ⟨γ * β, fun x e => by rw [← mulVec_mulVec, v x e, mulVec_smul, u x e, mul_smul]⟩
theorem w777366 (t : w514675 L a) : ∃ E Q : w427199 n ℚ_[l], ‖E‖ ≤ 1 ∧ ad L ℚ_[l] a * E = 0 ∧ E * ad L ℚ_[l] a = 0 ∧ E + ad L ℚ_[l] a * Q = 1 ∧
    E + Q * ad L ℚ_[l] a = 1 := by
  obtain ⟨Q, w087246, w105579, w358612⟩ := w147514 t
  have c : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := w358612 (Subalgebra.centralizer _ {ad L ℚ_[l] a}) (by rintro _ rfl; rfl) _ rfl
  exact ⟨_, Q, w312257 (A.v142819 n l).one_mem ((w110838 ((w317951 a).trans t.1) Q).trans w087246), w105579, by rw [← w105579, sub_mul, mul_sub, mul_assoc, ← c]; simp,
    sub_add_cancel _ _, by rw [← c, sub_add_cancel]⟩
theorem w344779 (w513829 : J ∈ w715738 L) (κ : ℚ_[l] →+* ℂ) (t : w514675 L a) (h : w954675 L g) (fx : ∀ x ∈ w595371 L a, g *ᵥ x = x) (μ : ℂ) :
    ∃ c : ℂ, ∀ x, ad L ℂ (κ ∘ a) *ᵥ x = μ • x → g.map κ *ᵥ x = c • x := by
  obtain ⟨E, Q, -, e1, e2, -, w694113⟩ := w777366 t
  have hA : ad L ℂ (κ ∘ a) = κ.mapMatrix (ad L ℚ_[l] a) := (w600122 κ a).symm
  have w445233 : ∀ y, ad L ℂ (κ ∘ a) *ᵥ y = 0 → E.map κ *ᵥ y = y := fun y e => by
    have := congrArg (κ.mapMatrix · *ᵥ y) w694113
    simp only [map_add, map_mul, map_one, add_mulVec, ← mulVec_mulVec, ← hA, e, mulVec_zero, add_zero, one_mulVec] at this
    exact this
  have k : ∀ y, ad L ℂ (κ ∘ a) *ᵥ y = 0 → g.map κ *ᵥ y = y ∧ ad L ℂ y ∈ Algebra.adjoin ℂ {ad L ℂ (κ ∘ a)} := fun y e => w445233 y e ▸
    w910061 κ ((LinearMap.eqLocus (g.map κ).mulVecLin .id ⊓ (Algebra.adjoin ℂ {ad L ℂ (κ ∘ a)}).toSubmodule.comap (w447472 L ℂ)).comap
      (E.map κ).mulVecLin) (fun x => by
        have m : E *ᵥ x ∈ w595371 L a := A.w458773.2 (by rw [mulVec_mulVec, e1, zero_mulVec])
        rw [Submodule.mem_comap, mulVecLin_apply, ← v225854]
        refine ⟨(v225854 _ _).symm.trans (congrArg (κ ∘ ·) (fx _ m)), show ad L ℂ (fun i => κ ((E *ᵥ x) i)) ∈ Algebra.adjoin ℂ _ from w600122 (L := L) κ (E *ᵥ x) ▸ ?_⟩
        refine Algebra.adjoin_induction (p := fun B _ => κ.mapMatrix B ∈ Algebra.adjoin ℂ {ad L ℂ (κ ∘ a)}) (fun B e => Algebra.subset_adjoin ?_)
          (fun c => ?_) (fun _ _ _ _ u v => by rw [map_add]; exact add_mem u v) (fun _ _ _ _ u v => by rw [map_mul]; exact mul_mem u v)
          (t.2.1 _ m)
        · exact (congrArg _ e).trans hA.symm
        · refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) (Subalgebra.algebraMap_mem _ (κ c))
          simp [algebraMap_matrix_apply, apply_ite κ]) y
  rcases eq_or_ne μ 0 with rfl | m
  · exact ⟨1, fun x e => (k x (e.trans (zero_smul _ _))).1.trans (one_smul _ _).symm⟩
  by_cases z : ∃ x, x ≠ 0 ∧ ad L ℂ (κ ∘ a) *ᵥ x = μ • x
  swap
  · exact ⟨0, fun x e => by rw [not_not.1 fun n => z ⟨x, n, e⟩, mulVec_zero, smul_zero]⟩
  obtain ⟨x, x0, e⟩ := z
  have ln : ∀ y, ad L ℂ (κ ∘ a) *ᵥ y = μ • y → ∃ c : ℂ, c • x = y := fun y q => by
    letI := LT.w797567 L ℂ
    letI := LT.la L ℂ
    haveI := LT.w881889 L ℂ w513829
    refine v532100 (a := κ ∘ a) (fun b u => (w445233 _ u).symm.trans ((mulVec_mulVec _ _ _).trans ?_)) (fun b u => v081207 (k b u).2) m x0 e q
    rw [hA, ← RingHom.mapMatrix_apply, ← map_mul, e2, map_zero, zero_mulVec]
  obtain ⟨c, hc⟩ := ln (g.map κ *ᵥ x) (by rw [← mulVec_smul, ← e, w954675.w059037 (g := g.map κ) (w473014 κ h), (k _ (w567354 _)).1])
  refine ⟨c, fun y q => ?_⟩
  obtain ⟨d, rfl⟩ := ln y q
  rw [mulVec_smul, ← hc, smul_comm]
open Classical in
theorem proj (w322294 : w608183.w210422) (w513829 : J ∈ w715738 L) (t : w514675 L a) (h : w490593 L g) (fx : ∀ x ∈ w595371 L a, g *ᵥ x = x) (w575353 : 0 < r) (r1 : r ≤ 1) :
    ∃ P : w427199 n ℚ_[l], ‖P‖ ≤ 1 ∧ P * P = P ∧ Pᵀ * w825663 L ℚ_[l] = w825663 L ℚ_[l] * P ∧
      (∀ x y, P *ᵥ x = x → P *ᵥ y = y → P *ᵥ ad L ℚ_[l] x *ᵥ y = ad L ℚ_[l] x *ᵥ y) ∧ (∀ M, Commute (ad L ℚ_[l] a) M → Commute P M) ∧
      ‖(g - 1) * P‖ ≤ r ∧ ∀ x, ‖x - P *ᵥ x‖ ≤ r⁻¹ * ‖g *ᵥ x - x‖ := by
  obtain ⟨⟨v⟩, it, -⟩ := w322294 l
  choose χ hχ using w344779 w513829 v.κ t h.1.2 fx
  obtain ⟨f, f1, f2, w207706⟩ := t.2.2
  have hA : ad L ℂ (v.κ ∘ a) = v.κ.mapMatrix (ad L ℚ_[l] a) := (w600122 v.κ a).symm
  have nm : ∀ (M : w427199 n ℚ_[l]) s, 0 ≤ s → (w779333 v.toVal s (v.κ.mapMatrix M) ↔ ‖M‖ ≤ s) := fun M s p =>
    (forall₂_congr fun i j => by rw [← v.nm]; rfl).trans (w968726 p).symm
  obtain ⟨O, hO⟩ : ∃ O : Subring ℂ, ∀ z, z ∈ O ↔ v.ν z ≤ 1 := ⟨{
    carrier := {z | v.ν z ≤ 1}, mul_mem' := fun p q => (v.ν.map_mul _ _).trans_le (mul_le_one₀ p (v.ν.nonneg _) q), one_mem' := v.ν.map_one.le
    add_mem' := fun p q => (v.w173738 _ _).trans (max_le p q), zero_mem' := v.ν.map_zero.trans_le zero_le_one
    neg_mem' := fun p => (v.ν.map_neg _).trans_le p }, fun _ => Iff.rfl⟩
  obtain ⟨S, p, p1, p2⟩ := w891608 O (A := ad L ℂ (v.κ ∘ a)) (fun i j => (hO _).2 (hA ▸ (nm _ _ zero_le_one).2 ((w317951 a).trans t.1) i j))
    (f1.map (algebraMap ℤ ℂ)) (by
      rw [Polynomial.aeval_map_algebraMap, hA]
      exact (Polynomial.aeval_algHom_apply v.κ.mapMatrix.toIntAlgHom _ f).trans ((congrArg _ f2).trans (map_zero _))) fun μ z => by
      rw [Polynomial.eval_map_algebraMap] at z
      obtain ⟨u, w⟩ := unit' v.w173738 (it v.toVal) (by rw [← map_natCast v.κ, v.nm]; exact w581521.E.w590302.v385814) f1 w207706 z
      rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap, hO, hO, map_inv₀]
      exact ⟨u, v.ν.pos_iff.1 (one_pos.trans_le w), inv_le_one_of_one_le₀ w⟩
  have w855738 : ∀ μ ∈ S, ∀ x, ad L ℂ (v.κ ∘ a) *ᵥ p μ *ᵥ x = μ • p μ *ᵥ x := fun μ m x => by rw [mulVec_mulVec, (p2 μ m).2, smul_mulVec]
  have ex : ∀ P : w579530 n ℂ, (∀ (μ : ℂ) x, ad L ℂ (v.κ ∘ a) *ᵥ x = μ • x → x ∈ P) → ∀ x, x ∈ P := fun P e x => by
    rw [← one_mulVec x, ← p1, sum_mulVec]
    exact sum_mem fun μ m => e μ _ (w855738 μ m x)
  have em : ∀ B B' : w427199 n ℂ, (∀ (μ : ℂ) x, ad L ℂ (v.κ ∘ a) *ᵥ x = μ • x → B *ᵥ x = B' *ᵥ x) → B = B' := fun B B' e =>
    ext_of_mulVec_single fun i => ex (LinearMap.eqLocus B.mulVecLin B'.mulVecLin) e _
  have hG : w954675 L (v.κ.mapMatrix g) := w473014 v.κ h.1.2
  obtain ⟨F, hF⟩ : ∃ F : (ℂ → ℂ) → w427199 n ℂ, ∀ φ (c : ℂ) x, g.map v.κ *ᵥ x = c • x → F φ *ᵥ x = φ c • x :=
    ⟨fun φ => LinearMap.toMatrix' (w534253.Φ (g.map v.κ).mulVecLin φ), fun φ c x e => (LinearMap.toMatrix'_mulVec _ x).trans (w534253.w645933 φ e)⟩
  have lm : ∀ φ s, 0 ≤ s → (∀ c, v.ν (φ c) ≤ s) → w779333 v.toVal s (F φ) := fun φ s s0 e i j => by
    rw [← mul_one (F φ), ← p1, mul_sum, Matrix.sum_apply]
    refine w608183.v660036 _ s0 fun μ m => ?_
    rw [show F φ * p μ = φ (χ μ) • p μ from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, hF φ _ _ (hχ μ _ (w855738 μ m _)), smul_mulVec]]
    exact (map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) ((hO _).1 ((p2 μ m).1 i j))).trans (e _))
  obtain ⟨ι, hι⟩ : ∃ ι : ℂ → ℂ, ∀ c, ι c = if v.ν (c - 1) < r then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hP := fun μ x e => (hF ι _ x (hχ μ x e)).trans (congrArg (· • x) (hι _))
  choose P w188036 using fun i j => v.fix (F ι i j) fun σ d => congrFun₂ (em ((F ι).map σ) (F ι) fun μ x e => by
    have k : ∀ (M : w427199 n ℂ) y, M.map σ *ᵥ σ ∘ y = σ ∘ (M *ᵥ y) := fun M y => funext fun i => (σ.toRingHom.map_mulVec M y i).symm
    obtain ⟨y, rfl⟩ : ∃ y, σ ∘ y = x := ⟨σ.symm ∘ x, funext fun _ => σ.apply_symm_apply _⟩
    obtain ⟨c, hc⟩ := σ.surjective (χ μ)
    have := k (g.map v.κ) y
    rw [show (g.map v.κ).map σ = g.map v.κ from Matrix.ext fun i j => d _, hχ μ _ e, ← hc] at this
    rw [hP μ _ e, k, hF ι c y (funext fun i => σ.injective ((congrFun this i).symm.trans (map_mul σ _ _).symm)), hι, ← hc, ← v.iso σ d,
      map_sub, map_one]
    split_ifs <;> simp) i j
  replace w188036 : v.κ.mapMatrix (of P) = F ι := Matrix.ext w188036
  have inj : Function.Injective (v.κ.mapMatrix : w427199 n ℚ_[l] → _) := Matrix.map_injective v.κ.injective
  have w117922 : ∀ x, v.κ ∘ (of P *ᵥ x) = F ι *ᵥ v.κ ∘ x := fun x => w188036 ▸ v225854 _ x
  refine ⟨of P, (nm _ _ zero_le_one).1 (w188036 ▸ lm ι 1 zero_le_one fun c => by rw [hι]; split_ifs <;> simp), inj ?_, inj ?_,
    fun x y u w => v.κ.injective.comp_left ?_, fun M c => inj ?_, (nm _ _ w575353.le).1 ?_, fun x => ?_⟩
  · rw [map_mul, w188036]
    refine em _ _ fun μ x e => ?_
    rw [← mulVec_mulVec, hP μ x e, mulVec_smul, hP μ x e]
    split_ifs <;> simp
  · have w136914 : ∀ c c', c * c' = 1 → v.ν (c - 1) < r → v.ν (c' - 1) < r := fun c c' e u => by
      have w := v.w173738 c (1 - c)
      rw [add_sub_cancel, map_one, v.ν.map_sub, le_max_iff] at w
      replace w := w.resolve_right (u.trans_le r1).not_ge
      rw [← e, ← mul_one_sub, map_mul, v.ν.map_sub] at u
      exact (le_mul_of_one_le_left (v.ν.nonneg _) w).trans_lt u
    rw [map_mul, map_mul, w367697, show v.κ.mapMatrix (of P)ᵀ = (v.κ.mapMatrix (of P))ᵀ from rfl, w188036]
    refine em _ _ fun μ y q => dotProduct_eq _ _ (ex (LinearMap.eqLocus (dotProductBilin ℂ ℂ _) (dotProductBilin ℂ ℂ _)) fun ν x e => ?_)
    have k := congrArg (x ⬝ᵥ · *ᵥ y) (hG.w825663 (g' := v.κ.mapMatrix g⁻¹) (by rw [← map_mul, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), map_one]))
    simp only [← mulVec_mulVec, dotProduct_mulVec x (_)ᵀ, vecMul_transpose, RingHom.mapMatrix_apply, hχ μ y q, hχ ν x e, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_left_eq_self₀] at k
    change _ ⬝ᵥ x = _ ⬝ᵥ x
    rw [dotProduct_comm, dotProduct_comm _ x, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (_)ᵀ, vecMul_transpose, hP μ y q, hP ν x e,
      mulVec_smul, smul_dotProduct, dotProduct_smul]
    rcases k with k | k
    · rw [if_congr ⟨w136914 _ _ k, w136914 _ _ ((mul_comm _ _).trans k)⟩ rfl rfl]
    · rw [k, smul_zero, smul_zero]
  · change v.κ ∘ _ = v.κ ∘ _
    rw [w117922, w601897, ← u, ← w, w117922, w117922, mulVec_mulVec _ (ad _ _ _), mulVec_mulVec]
    refine congrArg (· *ᵥ _) (ex (LinearMap.eqLocus (LinearMap.mulLeft ℂ (F ι) ∘ₗ LinearMap.mulRight ℂ (F ι) ∘ₗ w447472 L ℂ ∘ₗ (F ι).mulVecLin)
      (LinearMap.mulRight ℂ (F ι) ∘ₗ w447472 L ℂ ∘ₗ (F ι).mulVecLin)) (fun μ x e => em _ _ fun ν y q => ?_) _)
    change (F ι * (ad L ℂ (F ι *ᵥ x) * F ι)) *ᵥ y = (ad L ℂ (F ι *ᵥ x) * F ι) *ᵥ y
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP μ x e, hP ν y q]
    split_ifs with c c'
    · rw [one_smul, one_smul, hF ι (χ μ * χ ν) _ ((hG.w059037 x y).trans (by
        rw [RingHom.mapMatrix_apply, hχ μ x e, hχ ν y q, w758509, smul_mulVec, mulVec_smul, smul_smul])), hι, if_pos, one_smul]
      rw [show χ μ * χ ν - 1 = (χ μ - 1) * (χ ν - 1) + (χ μ - 1 + (χ ν - 1)) by ring]
      exact (v.w173738 _ _).trans_lt (max_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_right (v.ν.nonneg _) (c'.le.trans r1)).trans_lt c))
        ((v.w173738 _ _).trans_lt (max_lt c c')))
    all_goals simp [w611040]
  · rw [map_mul, map_mul, w188036]
    refine em _ _ fun μ x e => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP μ x e, mulVec_smul, hP μ]
    rw [mulVec_mulVec, hA, ← map_mul, c.eq, map_mul, ← mulVec_mulVec, ← hA, e, mulVec_smul]
  · rw [map_mul, map_sub, map_one, w188036, em ((_ - 1) * F ι) (F fun c => ι c * (c - 1)) fun μ x e => by
      rw [← mulVec_mulVec, hF _ _ x (hχ μ x e), hF _ _ x (hχ μ x e), mulVec_smul, sub_mulVec, one_mulVec, RingHom.mapMatrix_apply, hχ μ x e,
        mul_smul, sub_smul, one_smul]]
    refine lm _ _ w575353.le fun c => ?_
    rw [hι]
    split_ifs with u <;> simp [w575353.le, le_of_lt, u]
  · have k := (lm (fun c => (1 - ι c) / (c - 1)) r⁻¹ (by positivity) fun c => by
      rw [hι]
      split_ifs with u
      · simp [w575353.le]
      · simpa using inv_anti₀ w575353 (not_lt.1 u)).v821038 (x := v.κ ∘ ((g - 1) *ᵥ x)) (fun i => (v.nm _).trans_le (norm_le_pi_norm _ i))
      (by positivity) (norm_nonneg _)
    rw [v225854, mulVec_mulVec, em (F _ * _) ((1 - of P).map v.κ) fun μ x e => ?_, ← v225854, sub_mulVec, sub_mulVec, one_mulVec] at k
    · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (v.nm _).symm.trans_le (k i)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_sub, map_one, w188036, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec,
      RingHom.mapMatrix_apply, hχ μ x e, mulVec_sub, mulVec_smul, hF _ _ x (hχ μ x e), hP μ x e, smul_smul, ← sub_smul, ← sub_one_mul, hι]
    split_ifs with u
    · simp
    · rw [mul_div_cancel₀ _ fun z => u (by rwa [z, map_zero])]; simp
end w581521.w248003.w300739
