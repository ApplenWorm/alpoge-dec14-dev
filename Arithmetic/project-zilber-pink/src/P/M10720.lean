import P.M27992
import P.M48658

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w896752
open Matrix Finset w765703 w820644 w581521.L
open E (w870640)
open w926680 (w871141)
section
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {a y : w295602 n K} {c : ℕ} {i : ℤ}
theorem w719129 : y ∈ wt L a i ↔ ad L K a *ᵥ y = (i : K) • y := Module.End.mem_eigenspace_iff
theorem w800385 (z : w873665 L c a) {M : Type} [AddCommGroup M] {f g : w295602 n K →+ M}
    (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, f y = g y) (y : w295602 n K) : f y = g y := by
  have m : y ∈ ⨆ i : Set.Icc (-c : ℤ) c, wt L a i := by rw [iSup_subtype]; exact z.ge trivial
  exact Submodule.iSup_induction _ (motive := fun y => f y = g y) m (fun i => h i (abs_le.2 i.2)) (by simp)
    fun x y p q => by rw [map_add, map_add, p, q]
theorem w382937 {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  ext fun i j => by simpa using congrFun (h j) i
theorem w306400 (z : w873665 L c a) {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, A *ᵥ y = B *ᵥ y) :
    A = B := w382937 fun _ => w800385 z (f := A.mulVecLin.toAddMonoidHom) (g := B.mulVecLin.toAddMonoidHom) h _
theorem w097886 {A : w427199 n K} (h : A * ad L K a = ad L K a * A) (m : y ∈ wt L a i) : A *ᵥ y ∈ wt L a i := w719129.2 (by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, w719129.1 m, mulVec_smul])
theorem w737641 (z : w873665 L c a) {g A : w427199 n K} {f : ℤ → K} (k : ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = f i • y)
    (h : A * ad L K a = ad L K a * A) : A * g = g * A := w306400 z fun i _ y m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, k i y m, k i _ (w097886 h m), mulVec_smul]
theorem w329292 {e : w427199 n K} (h : e ∈ w481399 L K) (a : w295602 n K) : ad L K (e *ᵥ a) = e * ad L K a := w382937 fun j => by
  rw [w605519, mulVec_mulVec, ← h, ← mulVec_mulVec, w605519, mulVec_neg, neg_neg, mulVec_mulVec]
variable {T : Submodule K (w295602 n K)} (R : w288919 L T)
theorem w780812 (h : a ∈ T) (y : w295602 n K) : ad L K a *ᵥ y = ∑ j, R.α j a • R.π j *ᵥ y := by
  have := (R.w648953 a h).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
  refine this.trans (sum_congr rfl fun j _ => ?_)
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
  rw [← e, mulVec_smul, ((R.w648953 a h).2 j).1, smul_comm]
theorem w260860 (h : a ∈ T) (m : y ∈ wt L a i) (j : Fin R.m) : R.π j *ᵥ y = 0 ∨ R.α j a = i := by
  have := congrArg (R.π j *ᵥ ·) ((w780812 R h y).symm.trans (w719129.1 m))
  simp only [mulVec_sum, mulVec_smul] at this
  rw [sum_eq_single j (fun k _ d => ?_) (by simp)] at this
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
    rw [show R.π j *ᵥ R.π j *ᵥ y = R.π j *ᵥ y by rw [← e, mulVec_smul, (R.w314679 j).2.1], ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
    rw [← e, mulVec_smul, (R.w314679 k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem w189185 (h : a ∈ T) (z : w873665 L c a) (j : Fin R.m) : ∃ k : ℤ, |k| ≤ c ∧ R.α j a = k := by_contra fun d => (R.w314679 j).1 (by
  rw [← (R.w314679 j).2.1, w306400 z (B := 0) fun i b y m => ((w260860 R h m j).resolve_right fun e => d ⟨i, b, e⟩).trans
    (zero_mulVec _).symm, zero_mulVec])
end
section
variable {n : ℕ} {L : w148367 n} {a : w295602 n ℂ} {c : ℕ} {u u' : ℂ} {g g' : w427199 n ℂ}
theorem w450368 (h : v405338 L a u g) (h' : v405338 L a u' g') : v405338 L a (u * u') (g * g') := fun i y m => by
  rw [← mulVec_mulVec, h' i y m, mulVec_smul, h i y m, smul_smul, mul_zpow, mul_comm]
theorem w210605 (z : w873665 L c a) (h : v405338 L a u g) (h' : v405338 L a u g') : g = g' := w306400 z fun i _ y m => (h i y m).trans (h' i y m).symm
theorem w695237 (z : w873665 L c a) (u0 : u ≠ 0) (h : v405338 L a u g) : w954675 L g := fun x =>
  w800385 z (f := (AddMonoidHom.mulLeft g).comp (w447472 L ℂ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight g).comp (w447472 L ℂ ∘ₗ mulVecLin g).toAddMonoidHom) (fun i _ x m => w306400 z fun j _ y m' => by
      change (g * ad L ℂ x) *ᵥ y = (ad L ℂ (g *ᵥ x) * g) *ᵥ y
      rw [← mulVec_mulVec, ← mulVec_mulVec, h (i + j) _ (w719129.2 (by
        rw [v511422, w719129.1 m, w719129.1 m', w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])), h i x m, h j y m', w758509,
        smul_mulVec, mulVec_smul, smul_smul, zpow_add₀ u0]) x
end
section
variable (v : Val ℂ) {r : ℝ} {u : ℂ}
theorem w978020 (r1 : 1 ≤ r) (a : v.ν u ≤ r) (b : v.ν u⁻¹ ≤ r) {c : ℕ} {k : ℤ} (h : |k| ≤ c) : v.ν (u ^ k - 1) ≤ r ^ c := by
  refine (sub_eq_add_neg _ (1 : ℂ) ▸ v.w173738 _ _).trans (max_le ?_ (by simpa using one_le_pow₀ r1))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) a _).trans (pow_le_pow_right₀ r1 (by simpa using h))
  · rw [← _root_.inv_zpow', zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) b _).trans (pow_le_pow_right₀ r1 (by simpa using h))
theorem w519750 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (m : ℕ) : v.ν (u ^ m - 1) ≤ r := by
  induction m with
  | zero => simpa using (v.ν.nonneg _).trans a
  | succ m h =>
    rw [show u ^ (m + 1) - 1 = (u ^ m - 1) * (u - 1) + ((u ^ m - 1) + (u - 1)) by ring]
    exact (v.w173738 _ _).trans (max_le ((map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) (a.trans r1)).trans h))
      ((v.w173738 _ _).trans (max_le h a)))
theorem w999156 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (b : v.ν (u⁻¹ - 1) ≤ r) (k : ℤ) : v.ν (u ^ k - 1) ≤ r := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast u m ▸ w519750 v r1 a m
  · rw [← _root_.inv_zpow', zpow_natCast]; exact w519750 v r1 b m
variable (pl : w210422) {q : ℕ} (q0 : 0 < q) (σ : ℂ ≃+* ℂ)
include pl q0
theorem w564647 (h : IsIntegral ℤ (q * u)) : v.ν (σ u) ≤ (v.ν q)⁻¹ := by
  have := (pl 2).2.1 v _ (map_isIntegral_int σ h)
  rw [map_mul, map_natCast, map_mul] at this
  exact (le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))).2 this |>.trans_eq (mul_one _)
theorem w614080 {a b : Type} {A : Matrix a b ℂ} (h : w789840 q A) : w779333 v (v.ν q)⁻¹ (A.map σ) := fun i j => w564647 v pl q0 σ (h i j)
theorem v207317 : 1 ≤ (v.ν q)⁻¹ := by simpa using w564647 v pl q0 (.refl ℂ) (u := 1) (by simpa using isIntegral_natCast q)
end
theorem tor (pl : w210422) {D : w063846} {x : w295602 D.n ℝ} {𝔱 : w508236 D.n} {δ : w427199 D.n ℚ} {R : w288919 D.L (v015092 𝔱)} {L : w870640} {q q₁ c : ℕ}
    (w022064 : w816339 x δ R L q) (d : q ∣ q₁) (q0 : 0 < q₁) {a : w295602 D.n ℂ} (h : a ∈ v015092 𝔱)
    (z : w873665 D.L c a) : ∃ g : ℂ → w427199 D.n ℂ, ∀ u, u ≠ 0 → v405338 D.L a u (g u) ∧ (∀ s ∈ v015092 𝔱, g u *ᵥ s = s) ∧
      (∃ k ∈ G D.L ℂ, k.1 = g u ∧ k⁻¹.1 = g u⁻¹) ∧ ((∃ k : _ → ℤ, g u = 1 + ∑ j, (u ^ k j - 1) • R.π j) ∧ ∀ F, w062698 F →
        (∀ z ∈ L, star z = z → z ∈ F) → u ∈ L ⊔ F → u * star u = 1 → w650035 F (g u)) ∧ ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) r,
        0 ≤ r → (∀ k : ℤ, |k| ≤ c → v.ν (σ u ^ k - 1) ≤ r) → w779333 v (r * (v.ν q₁)⁻¹) ((g u - 1).map σ) := by
  choose k w456038 w475049 using w189185 R h z
  have co : ∀ u, v405338 D.L a u (1 + ∑ j, (u ^ k j - 1) • R.π j) := fun u i y m => by
    have e : ∀ f : ℤ → ℂ, ∑ j, f (k j) • R.π j *ᵥ y = f i • ∑ j, R.π j *ᵥ y := fun f => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases w260860 R h m j with e | e
      · rw [e, smul_zero, smul_zero]
      · rw [Int.cast_injective ((w475049 j).symm.trans e)]
    have e' := (w719129.1 m).symm.trans (w780812 R h y)
    simp only [w475049, e Int.cast] at e'
    simp only [add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, e fun j => u ^ j - 1]
    rcases eq_or_ne i 0 with rfl | i0
    · simp
    · rw [← smul_right_injective _ (Int.cast_ne_zero.2 i0) e', sub_smul, one_smul, add_sub_cancel]
  refine ⟨_, fun u u0 => ⟨co u, fun s m => by simp [add_mulVec, sum_mulVec, smul_mulVec, fun j => (R.w314679 j).2.2.2 s m], ?_,
    ⟨⟨k, rfl⟩, fun F t r m e i j => w777801.w122386 w022064.pt.2.2 t r ?_ ?_⟩, fun v σ r w575353 b i j => ?_⟩⟩
  · have e := w210605 z (w450368 (co u) (co u⁻¹)) (g' := 1) fun i y _ => by rw [mul_inv_cancel₀ u0, _root_.one_zpow, one_smul, one_mulVec]
    exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨⟨w695237 z u0 (co _), w695237 z (inv_ne_zero u0) (co _)⟩,
      w183834.2 fun w m => w737641 z (co u) (m a)⟩, rfl, rfl⟩
  · rw [Matrix.add_apply, Matrix.sum_apply, one_apply]
    exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun l _ => mul_mem (sub_mem (zpow_mem m _) (one_mem _))
      ((le_sup_left : L ≤ _) ((w022064.pr l).2.2.1 i j)))
  · have inv : Function.Involutive R.w571971 := fun l => R.inj _ _ fun s m => by rw [((R.w648953 s m).2 _).2, ((R.w648953 s m).2 _).2, neg_neg]
    rw [Matrix.add_apply, Matrix.sum_apply, star_add, star_sum, ← inv.bijective.sum_comp fun l => ((u ^ k l - 1) • R.π l) i j]
    congr 1
    · rw [one_apply]; split_ifs <;> simp
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← (w022064.pr l).2.2.2.2.1, show k (R.w571971 l) = -k l from Int.cast_injective (α := ℂ) (by
      rw [Int.cast_neg, ← w475049, ← w475049, ((R.w648953 a h).2 _).2]), star_smul, star_sub, star_one, star_zpow₀,
      eq_inv_of_mul_eq_one_right e, _root_.inv_zpow', map_apply]
  · simp only [add_sub_cancel_left, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub,
      map_zpow₀, map_one]
    exact v660036 _ (mul_nonneg w575353 (inv_nonneg.2 (v.ν.nonneg _))) fun l _ => (map_mul _ _ _).trans_le
      (mul_le_mul (b _ (w456038 l)) (w614080 v pl q0 σ (w489444 (w022064.pr l).2.1 d) i j) (v.ν.nonneg _) w575353)
section
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q) {m : Type}
theorem w085679 {a b : Type} (A : Matrix a b ℚ) (σ : ℂ ≃+* ℂ) : (w871141 A).map σ = w871141 A := ext fun _ _ => map_ratCast σ _
theorem w709852 {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : w871141 (A * B) = w871141 A * w871141 B :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem w395442 {n : ℕ} : w871141 (1 : w427199 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w758845 (A : Matrix (Fin D₁.n) m ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul]
  rw [← Matrix.sum_mul, b.rat.2.2.2.2.2, Matrix.one_mul]
theorem w652169 {A B : Matrix (Fin D₁.n) m ℚ} (h : b.J' * w871141 A = b.J' * w871141 B) : A = B :=
  Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((w758845 b (w871141 A)).trans ((sum_congr rfl fun σ _ => by
    rw [← w085679 A σ, ← w085679 B σ, ← Matrix.map_mul, h, Matrix.map_mul]).trans (w758845 b (w871141 B)).symm))
theorem w480633 : b.J' * w871141 (w622489 ℚ b.ι) = ε := by
  have := congrArg (b.J' * ·) b.w403562.2.2.2.1
  simp only [← Matrix.mul_assoc, b.w403562.1, b.w403562.2.2.1] at this
  exact (congrArg _ (ext fun _ _ => Rat.cast_intCast _)).trans this
theorem w380714 (e : ε ∈ w481399 D.L ℂ) (y : w295602 D₁.n ℂ) : b.J' * ad D₁.L ℂ y = ad D.L ℂ (b.J' *ᵥ y) * b.J' := by
  have := congrArg (b.J' * ·) ((w329292 b.w403562.2.2.2.2.1 y).symm.trans ((congrArg _ (mulVec_mulVec _ _ _).symm).trans (b.w403562.2.2.2.2.2.2 _)))
  simp only [← Matrix.mul_assoc, b.w403562.1, b.w403562.2.2.1] at this
  rw [this, e, Matrix.mul_assoc, b.w403562.2.2.1]
theorem w169351 {X : GL (Fin D₁.n) ℂ} {Y : GL (Fin D.n) ℂ} {J : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : J * X.1 = Y.1 * J) :
    J * X⁻¹.1 = Y⁻¹.1 * J := by
  rw [← Matrix.one_mul (J * _), ← Y.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1, ← h, Matrix.mul_assoc, X.mul_inv, Matrix.mul_one]
theorem v387518 (pl : w210422) {l : w682678} (v : v921748 l) {r : ℝ} (w575353 : 0 ≤ r) {X : w427199 D₁.n ℚ_[l]} (h : ∀ σ : ℂ ≃+* ℂ, ∃ Y : w427199 D.n ℂ,
    b.J'.map σ * X.map v.κ = Y * b.J'.map σ ∧ w779333 v.toVal r (Y - 1)) : w779333 (w972854 l) (max ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) 1) X := by
  have p := inv_nonneg.2 (v.ν.nonneg q)
  have : w779333 v.toVal ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) (X.map v.κ - 1) := fun i j => by
    rw [w758845 b (_ - 1), Matrix.sum_apply]
    refine v660036 _ (by positivity) fun σ _ => (w614080 _ pl b.w910061.2.1 σ b.rat.2.2.1).mul ?_ p (by positivity) i j
    obtain ⟨Y, e, k⟩ := h σ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Matrix.one_mul] using
      k.mul (w614080 _ pl b.w910061.2.1 σ b.rat.2.2.2.1) w575353 p
  exact fun i j => (v.nm _).ge.trans (by
    simpa using (w867180 this (le_max_left _ _)).add (w867180 w770000 (le_max_right _ _)) i j)
end
end w581521.w608183.w896752
