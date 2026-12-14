import P.M68904
import P.M65558
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w508236
open Matrix NumberField w753068
open L (w954675 w178655 w605519 w758509 w550753 w512220 w963047 w611040 w198395 w003932)
open E (w870640)
open w926680 (w871141 w770535)
open W (w039537)

section
variable {n m : ℕ} {L : w148367 n} {L₁ : w148367 m} {T : Submodule ℂ (w295602 n ℂ)} (R : w288919 L T) {e ε π : w427199 n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : w275744 L L₁ J J' ε) {Y : w295602 m ℂ} {u : w295602 n ℂ}
def w596062 (L : w148367 n) (π : w427199 n ℂ) (u : w295602 n ℂ) : ℂ := u ⬝ᵥ w825663 L ℂ *ᵥ π *ᵥ u
theorem w725462 (σ : ℂ ≃+* ℂ) : σ (w596062 L π u) = w596062 L (π.map σ) (σ ∘ u) := by simp [w596062, dotProduct, mulVec, w825663, map_sum]
theorem w794211 (k : Fin R.m) (a b : w295602 n ℂ) : (R.π (R.w571971 k) *ᵥ a) ⬝ᵥ w825663 L ℂ *ᵥ b = a ⬝ᵥ w825663 L ℂ *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← w006948, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem w050577 (w075365 : w210422) (v : Val ℂ) {b r : ℝ} (w277002 : 0 ≤ b) (w575353 : 0 ≤ r) (h : w779333 v b π) (q : v080436 v r u) :
    v.ν (w596062 L π u) ≤ r * (1 * (b * r)) := v660036 Finset.univ (by positivity) fun i _ => (map_mul v.ν _ _).trans_le (mul_le_mul (q i)
  (w779333.v821038 (A := w825663 L ℂ) (fun _ _ => (w075365 2).2.1 v _ (isIntegral_intCast _)) (h.v821038 q w277002 w575353) one_pos.le (by positivity) i) (v.ν.nonneg _) w575353)
theorem w863670 (d : (w825663 L ℂ).det ≠ 0) {x : w295602 n ℂ} (t : x - e *ᵥ x ∈ T) (k : Fin R.m) (h : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (R.z j) * e = 0)
    (o : w596062 L (R.π k) u ≠ 0) : ad L ℂ x * R.π k = R.π k * ad L ℂ x := by
  have a : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (e *ᵥ x) * R.π j = 0 := fun j w => w231635 fun y => by
    obtain ⟨c, q⟩ := w217106 R j y
    rw [← mulVec_mulVec, ← q, mulVec_smul, w605519, mulVec_mulVec, h j w, zero_mulVec, neg_zero, smul_zero, zero_mulVec]
  have b : R.π k * ad L ℂ (e *ᵥ x) = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← w006948, mul_assoc, ← neg_neg (w825663 L ℂ * _), ← w003932, mul_neg, ← mul_assoc, ← transpose_mul,
      a _ fun w => o (by rw [w596062, ← w794211, w, zero_dotProduct]), transpose_zero, zero_mul, neg_zero])
  rw [← sub_add_cancel x (e *ᵥ x), w512220, add_mul, mul_add, b, w138806 R k t, w025120 R k t,
    a k fun w => o (by rw [w596062, w, mulVec_zero, dotProduct_zero])]
include p
theorem w883762 : w596062 L π (J' *ᵥ Y) = Y ⬝ᵥ w825663 L₁ ℂ *ᵥ J *ᵥ π *ᵥ J' *ᵥ Y := by rw [w198395, w648164 p, w198395, w596062]
theorem w828903 {ι : Matrix (Fin m) (Fin n) ℂ} (h : J * J' * ι = J) : J' * ι = ε := by
  rw [← p.c, ← p.a, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, h]
theorem w560425 {x : w295602 m ℂ} {t : GL (Fin m) ℂ} (h : w954675 L₁ t.1) (c : ∀ M, M * ad L₁ ℂ x = ad L₁ ℂ x * M → M * t.1 = t.1 * M)
    (q : ad L ℂ (J' *ᵥ x) * π = π * ad L ℂ (J' *ᵥ x)) : w596062 L π (J' *ᵥ t.1 *ᵥ Y) = w596062 L π (J' *ᵥ Y) := by
  have := congrArg (· *ᵥ Y) (c (J * π * J') (w231635 fun y => by
    simp only [← mulVec_mulVec]; rw [w560522 p, w917840 p, mulVec_mulVec _ π, ← q, ← mulVec_mulVec]))
  simp only [← mulVec_mulVec] at this
  rw [w883762 p, w883762 p, this, ← vecMul_transpose t.1 Y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.w825663 t.mul_inv]
theorem nil' (h : IsNilpotent (ad L₁ ℂ Y)) {w : w295602 n ℂ} {c : ℂ} (w579066 : w ≠ 0) (q : ad L ℂ (J' *ᵥ Y) *ᵥ w = c • w) : c = 0 := by
  by_cases z : J *ᵥ w = 0
  · rw [w605519, ← w510878 p, z, w611040, zero_mulVec, mulVec_zero, neg_zero, eq_comm, smul_eq_zero] at q
    exact q.resolve_right w579066
  · exact v509967 h z (by rw [w917840 p, q, mulVec_smul])
theorem w105234 (z : w957932 R e) (h : IsNilpotent (ad L₁ ℂ Y))
    (q : ∀ j, ad L ℂ (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * ad L₁ ℂ Y * J) *ᵥ a = 0) :
    (∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0) ∧ ad L ℂ (J' *ᵥ Y) * e = 0 := by
  have a : ∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0 := fun j w => by_contra fun o => by
    have t : R.c j ∈ T := (R.co j).1
    have := q j o _ t
    simp only [← mulVec_mulVec] at this
    rw [w605519, mulVec_neg, mulVec_neg, w510878 p, v180813 R t, v224196, neg_eq_zero, smul_eq_zero] at this
    exact this.elim two_ne_zero w
  have t := (R.dec (J' *ᵥ Y)).1
  have b : ad L ℂ (J' *ᵥ Y - ∑ k, R.π k *ᵥ J' *ᵥ Y) * e = ad L ℂ (J' *ᵥ Y) * e := by
    rw [w550753, w963047, sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    obtain ⟨c, w⟩ := w217106 R k (J' *ᵥ Y)
    by_cases o : R.π k *ᵥ J' *ᵥ Y = 0
    · rw [o, w611040, zero_mul]
    · rw [← w, w758509, smul_mul_assoc, a k o, smul_zero]
  refine ⟨a, b ▸ w231635 fun y => (mulVec_mulVec _ _ _).symm.trans ((v080706 R z (LinearMap.ker (mulVecLin _)) (R.w648953 _ t).1
    (fun k w => (((R.w648953 _ t).2 k).1).trans ?_) y).trans (zero_mulVec y).symm)⟩
  have := congrArg (· *ᵥ R.z k) b
  simp only [← mulVec_mulVec, w] at this
  rw [nil' p h (R.w314679 k).1 (this.symm.trans ((R.w648953 _ t).2 k).1), zero_smul]
theorem v447657 {x r : w295602 m ℝ} (hx : x ∈ w715738 L₁) (t : J' *ᵥ v337716 x ∈ T) (a : J.map w391106 = J) (a' : J'.map w391106 = J') (k : Fin R.m)
    (c : (R.π k).map w391106 = R.π (R.w571971 k)) : ‖w596062 L (R.π k) (J' *ᵥ v337716 r)‖ ≤ r ⬝ᵥ (-(w825663 L₁ ℝ * w178655 L₁ x)) *ᵥ r ∧
      (w596062 L (R.π k) (J' *ᵥ v337716 r) = 0 → R.π k *ᵥ J' *ᵥ v337716 r = 0) := by
  have s : star (v337716 r) = v337716 r := funext fun i => Complex.conj_ofReal _
  have i : R.π k *ᵥ J' *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ v337716 r = R.π k *ᵥ J' *ᵥ v337716 r := by
    rw [mulVec_mulVec _ J' J, p.a, mulVec_mulVec, mulVec_mulVec, w371712 R k p.e, ← mulVec_mulVec, mulVec_mulVec _ ε, p.c]
  have M : (-(w825663 L₁ ℝ * w178655 L₁ x)).map Complex.ofReal = -(w825663 L₁ ℂ * w178655 L₁ (v337716 x)) := by
    change Complex.ofRealHom.mapMatrix _ = _
    rw [w178655, w178655, two_smul, two_smul, map_neg, map_mul, map_add, map_add, map_one, map_pow, w581521.L.w325980, w581521.L.w108612]; rfl
  rw [w883762 p]
  have b := w917840 p (v337716 x) (R.π k *ᵥ J' *ᵥ v337716 r)
  have o : star (v337716 r - J *ᵥ R.π k *ᵥ J' *ᵥ v337716 r) ⬝ᵥ w825663 L₁ ℂ *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ v337716 r = 0 := by
    rw [star_sub, show star (J *ᵥ _) = _ from w828134 w391106 _ _, w828134, w828134, show w391106 ∘ v337716 r = _ from s, s, a, a', c, sub_dotProduct,
      w648164 p, w794211, i, ← w883762 p, w596062, sub_self]
  rw [mulVec_mulVec _ (ad L ℂ _), w138806 R k t, smul_mulVec, mulVec_smul] at b
  obtain ⟨w, hw⟩ : ∃ w, w = J *ᵥ R.π k *ᵥ J' *ᵥ v337716 r := ⟨_, rfl⟩
  rw [← hw] at b o i ⊢
  obtain ⟨μ, q, u⟩ : ∃ μ : ℂ, w825663 L₁ ℂ *ᵥ w = μ • (-(w825663 L₁ ℂ * w178655 L₁ (v337716 x))) *ᵥ w ∧ ‖μ‖ = 1 := by
    obtain rfl | w579066 := eq_or_ne w 0
    · exact ⟨1, by simp, norm_one⟩
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, w178655 L₁ (v337716 x) *ᵥ w = μ • w := ⟨1 + 2 * R.α k (J' *ᵥ v337716 x) * R.α k (J' *ᵥ v337716 x), by
      rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, b, smul_smul, smul_smul, add_smul,
        one_smul]⟩
    have h : μ * μ = 1 := smul_left_injective ℂ w579066 (show _ • w = _ • w by
      rw [mul_smul, ← q, ← mulVec_smul, ← q, mulVec_mulVec, w581521.L.w310680 (w581521.L.w178239 hx), one_mulVec, one_smul])
    exact ⟨-μ, by rw [neg_mulVec, neg_smul_neg, ← mulVec_mulVec, q, mulVec_smul, smul_smul, h, one_smul], by
      rw [norm_neg]; exact (mul_self_eq_one_iff.1 h).elim (· ▸ norm_one) (· ▸ (norm_neg _).trans norm_one)⟩
  have := w735293 (r := r ⬝ᵥ (-(w825663 L₁ ℝ * w178655 L₁ x)) *ᵥ r) (w581521.L.w444814 hx.2) (q.trans (congrArg (μ • · *ᵥ w) M.symm)) u o (by
    rw [s, ← w581521.L.w801708]; simp only [dotProduct, v337716, Complex.ofReal_sum, Complex.ofReal_mul]; rfl)
  rw [s] at this
  exact ⟨this.1, fun z => by rw [← i, this.2 z, mulVec_zero, mulVec_zero]⟩
end
theorem w534536 {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q) {w : w295602 D₁.n ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← b.rat.2.2.2.2.2, sum_mulVec]
  exact Finset.sum_eq_zero fun σ _ => by rw [w471523, ← mulVec_mulVec, h, mulVec_zero]

variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s} (κ : w886229 τ c₁ C C' q₁)
theorem w236842 (w075365 : w210422) (v : Val ℂ) {r : ℝ} (w575353 : 0 ≤ r) {U : w295602 κ.D₁.n ℂ} (h : v080436 v r U) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    v.ν (w596062 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ U)) ≤ (v.ν q₁)⁻¹ ^ 3 * r ^ 2 :=
  have w277002 := inv_nonneg.2 (v.ν.nonneg q₁)
  (w050577 w075365 v w277002 (mul_nonneg w277002 w575353) (w614080 (.refl ℂ) w075365 v (s.w022064.2.1.pr j).2.1 κ.num.1 κ.b.w910061.2.1)
    ((w614080 σ w075365 v κ.b.rat.2.2.2.1 dvd_rfl κ.b.w910061.2.1).v821038 h w277002 w575353)).trans_eq (by ring)
theorem w538968 (w075365 : w210422) {l : w682678} (m : l ∈ τ.𝓛) {y : w295602 κ.D₁.n ℚ_[l]} {r : ℝ} (w575353 : 0 ≤ r)
    (h : (∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ ((τ.v l).κ ∘ y) ≠ 0 → ad D.L ℂ (s.R'.z j) * i.e = 0) ∧
      ad D.L ℂ (κ.b.J' *ᵥ ((τ.v l).κ ∘ y)) * i.e = 0)
    (sp : ad κ.D₁.L ℚ_[l] y * (κ.d l m).e = 0 → v080436 (w972854 l) r ((κ.d l m).t₀⁻¹.1 *ᵥ y)) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    (τ.v l).ν (w596062 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ ((τ.v l).κ ∘ y))) ≤ ((τ.v l).ν q₁)⁻¹ ^ 3 * r ^ 2 := by
  have w265582 := (κ.on l m).2.2.2.2.2.2
  generalize κ.d l m = d at *
  generalize τ.v l = v at *
  have p := w254877 κ.b s.w451517.1.fa.2.2.1
  have w412269 : ∀ σ ρ, w822690 i.F σ ρ → κ.b.J'.map σ = κ.b.J'.map ρ := fun σ ρ a => Matrix.ext fun x y => a _ (κ.b.rat.2.1 x y)
  have U := w236842 κ w075365 v.toVal w575353 (U := v.κ ∘ (d.t₀⁻¹.1 *ᵥ y)) fun k => (v.nm _).trans_le (sp (w231635 fun w => w421579.w296646 v.κ (by
    rw [zero_mulVec, w421579.v098781]
    refine w534536 κ.b fun σ => ?_
    by_cases w685942 : ∃ ρ, v.v821721 ρ ∧ w822690 i.F σ ρ
    · obtain ⟨ρ, w685942, a⟩ := w685942
      rw [w412269 σ ρ a, ← show ρ ∘ v.κ ∘ _ = v.κ ∘ _ from funext fun k => w685942 _, ← w828134, w828134 v.κ, w471523, w600122, mulVec_mulVec,
        ← Matrix.mul_assoc, p.w905064, Matrix.mul_assoc, w265582.on.2.1, ← Matrix.mul_assoc, h.2, Matrix.zero_mul, zero_mulVec, w421579.v098781]
    · rw [← d.cut.2.2.1, ← mul_assoc, ← d.cut.1, mul_assoc, ← mulVec_mulVec, w828134, mulVec_mulVec, (w265582.off σ w685942).1,
        zero_mulVec])) k)
  obtain ⟨t, w055576, t1, t2⟩ := w421579.tor ((w421579.w899071 v.κ).2 d.ty.1.w084346.2.1) (u := (l.1 : ℂ) ^ (τ.a l : ℤ))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero))
  have := w421579.w800385 d.ty.1.w084346.2.1 (fun y => t.1 *ᵥ (v.κ ∘ y) = v.κ ∘ (d.t₀.1 *ᵥ y)) (by rw [mulVec_zero, w421579.v098781, mulVec_zero])
    (fun x y a b => by rw [mulVec_add, w421579.v689061, w421579.v689061, mulVec_add, a, b]) (fun k _ y a => by
      rw [t1 k _ ((w421579.w097886 v.κ).2 a), d.tt.2.2 k y a, w421579.w921474, map_zpow₀, map_natCast, _root_.zpow_mul]) (d.t₀⁻¹.1 *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  by_cases w685942 : ∃ ρ, v.v821721 ρ ∧ w822690 i.F σ ρ
  · obtain ⟨ρ, w685942, a⟩ := w685942
    obtain ⟨k, hk⟩ := (s.w022064.2.1.pr j).2.2.2.2.2 ρ.symm
    rw [w412269 σ ρ a, ← show ρ ∘ v.κ ∘ y = v.κ ∘ y from funext fun k => w685942 _, ← w828134,
      show s.R'.π j = (s.R'.π k).map ρ from Matrix.ext fun x y => by simp [← hk], ← w725462, v.iso ρ w685942]
    by_cases o : w596062 D.L (s.R'.π k) (κ.b.J' *ᵥ (v.κ ∘ y)) = 0
    · rw [o, map_zero]; positivity
    rw [← this, w560425 p (w421579.w306240.1 w055576).1 t2 (w863670 s.R' (L.w084195 D.mem) ?_ k h.1 o)]
    · exact U (.refl ℂ) k
    rw [w265582.on.2.2.2]
    obtain w | w := τ.w504903.mem.2.2.2.2 <;> rw [w]
    exacts [Submodule.span_mono (Set.image_mono s.w451517.2.1) s.w451517.1.mu.2.2.2.2.1, (sub_self τ.x).symm ▸ zero_mem _]
  · rw [← this, w560425 (p.map σ) (w421579.w306240.1 w055576).1 t2 (by
      rw [← d.cut.2.2.2.1, w828134, mulVec_mulVec, (w265582.off σ w685942).1, zero_mulVec, w611040, zero_mul, mul_zero])]
    exact U σ j

theorem v081207 (w883369 : w792789) (w209878 : w424224) (w075365 : w210422) (w770129 : w374916) : w250134 := by
  intro c c₁
  refine (w883369 c₁).imp fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e w110838 pa w942729
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := v460242 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := w254877 κ.b s.w451517.1.fa.2.2.1
  have q0 := κ.b.w910061.2.1
  have w959806 : w871141 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (v337716 (w729349 y')) := w600122 (Rat.castHom ℂ) y'
  have w370372 : IsNilpotent (ad κ.D₁.L ℂ (v337716 (w729349 y'))) := w959806 ▸ w110838.map (Rat.castHom ℂ).mapMatrix
  have ce := w105234 s.R' p (w337609 s w770129) w370372 (w959806 ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ v337716 (w729349 y')) = κ.b.J'.map σ *ᵥ v337716 (w729349 y') := fun σ =>
    (w828134 σ _ (v337716 (w729349 y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => v447657 s.R' (p.map σ) (r := w729349 y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.w910061.2.2.1.2.2.2.1 _ s.w022064.2.1.pt.1.1)) (by
      rw [w886229.x', w039537, L.w801708, show Matrix.map _ Complex.ofReal = (w622489 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [w622489],
        mulVec_mulVec, ← w471523, w828903 p κ.b.w403562.2.2.2.1]
      exact w607510 s.R' (p.map σ).e (L.w101330.2 fun φ =>
        L.w990276.1 s.w022064.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (v382633 s κ.b.rat.1 σ) (v382633 s κ.b.rat.2.1 σ) k (s.w022064.2.1.pr k).2.2.2.2.1
  have w173738 : ∀ (l : w682678) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (w596062 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ v337716 (w729349 y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [w421579.w045500 _ h]; exact one_le_pow₀ (v596482 l)
    have w761905 : v080436 (w972854 l) 1 (Rat.castHom ℚ_[l] ∘ w684624 y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have w445233 : Rat.castHom ℚ_[l] ∘ y' = (w733344 l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ w684624 y) := e ▸ w828134 _ _ _
    rw [show v337716 (w729349 y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, w117922, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine w538968 κ w075365 m (by positivity) ce (fun z => w502688 (sp l m k ((κ.on l m).2.2.1 ▸ w117922) _ z ?_) ?_) σ j
      · rw [w445233, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ w779333.v821038 kK.1.2.1.1 w761905 one_pos.le one_pos.le
      · rw [pow_mul', ← w421579.w045500 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine w236842 κ w075365 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [w445233]
      refine (w779333.v821038 ((tr.2.2 l).1 m).1 w761905 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← w378530 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ v337716 (w729349 y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have w532672 : ∀ k, (κ.b.J' *ᵥ v337716 (w729349 y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      v308409 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * w596062 D.L (s.R'.π j) (κ.b.J' *ᵥ v337716 (w729349 y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (w532672 k)
        (v308409 (A := w825663 D.L ℂ) (fun _ _ => intCast_mem _ _) (v308409 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.w022064.2.1.pr j).2.2.1 a b)) w532672) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * w596062 D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ v337716 (w729349 y')) := fun φ => by
      obtain ⟨σ, h⟩ := w209888.w119390.w800825 (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.w022064.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [w725462, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ w770535 κ.D₁ κ.x' (w729349 y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := w209878 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * w770535 κ.D₁ κ.x' (w729349 y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (w173738 ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) w942729 Module.finrank_pos.ne').not_ge this)
  have t := v509008 s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ v337716 (w729349 y') = 0 := L.w128633 D.mem (w325698 s.R' (fun b w => by rw [zero_mulVec, (s.R'.w648953 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.w648953 _ t).2 k).1, nil' p w370372 (s.R'.w314679 k).1 ((s.R'.w648953 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (w534536 κ.b fun σ => by rw [← sY, u, w421579.v098781]) k))
  have : w684624 y = 0 := by rw [← one_mulVec (w684624 y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end w581521.w608183.w508236
