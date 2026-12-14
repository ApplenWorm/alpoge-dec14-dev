import P.M59330
import P.M13423
import P.M76441

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial w581521.L
open Lie (w059037 v298013)
open NormedSpace (exp)
open w245920 (w704041 w704268)
open w851932 (v050344)
variable {n m : ℕ} {D D₁ : w063846} {y : w295602 D.n ℝ}

theorem w983705 (h : y ∈ D.X) : ∃ U, D.v970510 U y ∧ U ≤ D.v804134 y ∧ D.w107538 (D.v804134 y) ≤ U := by
  obtain ⟨U, s, a, b⟩ : ∃ U, D.Sub U ∧ w398963 (D.v804134 y) ⊓ D.pp y ≤ w398963 U ∧ ∀ V, D.Sub V → w398963 (D.v804134 y) ⊓ D.pp y ≤ w398963 V → U ≤ V :=
    ⟨sInf {V | D.Sub V ∧ w398963 (D.v804134 y) ⊓ D.pp y ≤ w398963 V}, w771077 fun _ => And.left, fun _ c => w791294.2 fun _ d => d.2 c,
      fun V c d => sInf_le ⟨c, d⟩⟩
  have le := b _ (w958473 h).2.1 inf_le_left
  have c : ∀ x ∈ D.v804134 y, ad D.L ℝ y *ᵥ w729349 x ∈ w398963 U := fun x k => a ⟨(w115923 (w958473 h)).2.2 x k, _, rfl⟩
  have e : ∀ w, w ∈ w234091.w568142 D (D.v804134 y) U ↔ ∀ x ∈ D.v804134 y, ad D.L ℚ w *ᵥ x ∈ U := fun w => by simp [w234091.w568142, w605519 w]
  refine ⟨U, ⟨⟨h, s, fun x k => c x (le k)⟩, fun V d f => b V d ((le_inf a inf_le_right).trans f)⟩, le, Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, k, x', k', rfl⟩
  refine (e x).1 ((show D.v804134 y ≤ w234091.w568142 D (D.v804134 y) U from sInf_le ⟨fun w p w' p' => (e _).2 fun z q => ?_, w990276.2 fun φ => (e _).2 fun z q =>
    w194913 φ y z ▸ w990276.1 (c z q) φ⟩) k) x' k'
  rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((e w).1 p _ (le ((e w').1 p' z q))) ((e w').1 p' _ (le ((e w).1 p z q)))
theorem w265582 {l : ℕ} [Fact l.Prime] (j : ℚ_[l] →+* ℂ) {u : ℕ → w427199 n ℤ} {v : ℕ → w427199 m ℤ} {a : w427199 n ℤ_[l]} {b : w427199 m ℤ_[l]} {α β}
    (h : w502244 u v α β) (p : ∀ j i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i') (q : ∀ j i i', (l : ℤ_[l]) ^ j ∣ b i i' - v (l ^ j) i i') :
    v950947 j b * v083616 α = v083616 β * v950947 j a := by
  obtain ⟨d, A, B, d0, e, f, c⟩ := h
  have k : b * A.map Int.cast = B.map Int.cast * a := Matrix.ext fun i i' => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨s, t⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.p_nonunit z
    have := dvd_sub (dvd_add (Int.cast_dvd_cast (α := ℤ_[l]) _ _ (c _ (pow_pos (NeZero.pos l) (s + 1)) i i')) (by
      exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (q (s + 1) i r).mul_right (A r i')))
      (by exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (p (s + 1) r i').mul_left (B i r))
    exact t (show _ ∣ ∑ r, b i r * A r i' - ∑ r, B i r * a r i' by simpa [Matrix.mul_apply, mul_sub, sub_mul] using this))
  have g : ∀ {A : Matrix (Fin m) (Fin n) ℤ} {α}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
      (A.map Int.cast).map (j.comp PadicInt.Coe.ringHom) = (d : ℂ) • v083616 α := fun e => Matrix.ext fun i i' => by
    simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i i')
  replace k := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (j.comp PadicInt.Coe.ringHom)) k).trans Matrix.map_mul)
  rw [g e, g f, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') k
theorem w035819 (Q : w704041 m ℂ) (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) : 
    ∃ Q', ∀ g : w427199 n ℂ, w382967 Q' g = w382967 Q (X * g * Y) :=
  ⟨Q.aeval fun i => ∑ b, (∑ a, .C (X i.1 a) * .X (a, b)) * .C (Y b i.2), fun g => (MvPolynomial.comp_aeval_apply _
    (MvPolynomial.aeval _) Q).trans (congrArg (Q.eval ·) (funext fun i => by simp [Matrix.mul_apply]))⟩
theorem w620623 {α : Matrix (Fin m) (Fin n) ℚ} (h : Function.Injective α.mulVec) : ∃ β : Matrix (Fin n) (Fin m) ℚ, β * α = 1 :=
  let ⟨f, e⟩ := (toLin' α).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem w728465 {k : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin k) ℚ) : v083616 (α * β) = v083616 α * v083616 β :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem w501138 : v083616 (1 : w427199 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w587198 (α : Matrix (Fin m) (Fin n) ℚ) (y : w295602 n ℝ) : v083616 α *ᵥ v665522 y = v665522 (w343542 α *ᵥ y) :=
  (mulVec_smul _ _ _).trans (congrArg _ (funext fun i => by simp [mulVec, dotProduct, v337716, w343542]))
theorem v113546 {φ : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : ∀ x, φ * ad D₁.L ℂ x = ad D.L ℂ (φ *ᵥ x) * φ) {c : w295602 D.n ℂ}
    (z : ad D.L ℂ c * φ = 0) {x x' : w295602 D₁.n ℂ} (a : w792351 D.L (φ *ᵥ x + c)) (k : w773707 (w059037 D₁.L ℂ) x x') : ∃ l : List (w295602 D.n ℂ),
      (∀ Z ∈ l, (∃ w, Z = φ *ᵥ w) ∧ ad D.L ℂ Z ^ 3 = 0) ∧ v298013 D.L (l.map D.e2).prod ∧ (l.map D.e2).prod *ᵥ (φ *ᵥ x + c) = φ *ᵥ x' + c := by
  have s : ∀ a b, φ *ᵥ a + c - (φ *ᵥ b + c) = φ *ᵥ (a - b) := fun a b => by rw [add_sub_add_right_eq_sub, mulVec_sub]
  have b : ∀ a b, w059037 D.L ℂ (φ *ᵥ a + c) (φ *ᵥ b + c) = φ *ᵥ w059037 D₁.L ℂ a b := fun a b => by
    rw [w059037, w059037, w512220, add_mulVec, mulVec_add, mulVec_add, w605519 _ c, w567354]
    simp only [mulVec_mulVec, z, h, zero_mulVec, neg_zero, add_zero]
  induction k with
  | refl => exact ⟨[], by simp, ⟨isUnit_one, fun x => by simp⟩, one_mulVec _⟩
  | @tail _ q k e i =>
    obtain ⟨l, l1, w079641, w166225⟩ := i
    obtain ⟨Z, w617143, w020316, w209388⟩ := v481252 (y := φ *ᵥ q + c) (w403913 (w881288 (φ *ᵥ · + c) _ s b k) a).1
      (by rw [b, s, s]; exact e.imp (congrArg _) (congrArg _))
    exact ⟨Z :: l, List.forall_mem_cons.2 ⟨⟨w617143.elim (fun e => ⟨_, e.trans (s _ _)⟩) fun e => ⟨_, e.trans (s _ _)⟩, w020316⟩, l1⟩,
      ⟨(IsUnit.of_mul_eq_one _ (w607369 w020316)).mul w079641.1, (w226215 w020316).mul w079641.2⟩, (mulVec_mulVec _ _ _).symm.trans (w166225 ▸ w209388.symm)⟩

theorem w271128 : w489584 := fun _ _ w401430 w641148 _ w983177 w283685 hul S ht D y k hk l _ j => by
  obtain ⟨_, t, u1, w780697⟩ := w983705 hk.1
  obtain ⟨D₁, φ, w072722, i, rfl⟩ := w983177.1 D _ y t
  obtain ⟨D', α, U₀, ho, i', ⟨s1, E, p, s2, w624511⟩, m, w237499⟩ := hul D₁ w072722.1
  obtain ⟨r₀, _, r2, w942729⟩ := w641148 D' U₀ ⟨s1, E, p, s2, w624511⟩
  have w253539 := ho.2 _ w072722.1.1.1
  obtain ⟨a1, a2⟩ := w983177.2 D₁ D (S.C _) (S.C _) φ _ y w072722
  obtain ⟨a3, w560602⟩ := w983177.2 D₁ D' (S.C _) (S.C _) α D₁.y₀ _ ⟨w072722.1, w253539, fun x _ => ⟨fun x' _ => by
    rw [mulVec_mulVec, ho.1, mulVec_mulVec], by rw [← w506176, mulVec_mulVec, mulVec_mulVec, w381899 ho]; rfl⟩⟩
  obtain ⟨k₁, l1, h1⟩ := (a2 k).1 i hk
  obtain ⟨k₂, w079641, h2⟩ := (w560602 k₁).2 ho rfl h1
  obtain ⟨h', c', hu⟩ := ht D' ⟨E, p, s2⟩ r₀ r2 _ k₂ (w942729 _ w253539 (w034229.1 (w990276.2 fun _ => m _))) h2 l j
  obtain ⟨ρ, w747348, -⟩ := w283685 D _ k y l hk
  obtain ⟨ρ₁, w583709, -⟩ := w283685 D₁ _ k₁ _ l h1
  obtain ⟨ψ, e1⟩ := w620623 i
  obtain ⟨β, e2⟩ := w620623 i'
  replace e2 := (w728465 _ _).symm.trans ((congrArg v083616 e2).trans w501138)
  have hα : ∀ x, v083616 α * ad D₁.L ℂ x = ad D'.L ℂ (v083616 α *ᵥ x) * v083616 α := w883293 (Rat.castHom ℂ) ho.1
  have hφ : ∀ x, v083616 φ * ad D₁.L ℂ x = ad D.L ℂ (v083616 φ *ᵥ x) * v083616 φ := w883293 (Rat.castHom ℂ) fun x => ext_iff_mulVec.2 fun x' => by
    rw [← mulVec_mulVec, (w072722.2.2 x trivial).1 x' trivial, mulVec_mulVec]
  have g : ∀ σ a, v050344 k₂ σ → w704268 (S.C D') σ _ _ a → v950947 j a * v083616 α = v083616 α * v950947 j (ρ₁ σ) ∧ v950947 j (ρ σ) * v083616 φ = v083616 φ * v950947 j (ρ₁ σ) :=
    fun σ a f ⟨w, p, q⟩ =>
      let ⟨_, p1, w087246⟩ := ((w583709 σ fun z h => f z (w079641 h)).1 _).2 rfl
      let ⟨_, p2, w105579⟩ := ((w747348 σ fun z h => f z (w079641 (l1 h))).1 _).2 rfl
      ⟨w265582 j (a3 _ _ _ p1 p) w087246 q, w265582 j (a1 _ _ _ p1 p2) w087246 w105579⟩
  have lin : ∀ X Y Z : w427199 D'.n ℂ, (∀ σ a, v050344 k₂ σ → w704268 (S.C D') σ _ _ a → X * v950947 j a * Y = Z) → X * ad D'.L ℂ h' * Y = 0 :=
    fun X Y Z h => by
      have k : ∀ z, z ≠ 0 → X * v116123 (ad D'.L ℂ h') z * Y = Z := fun z z0 => Matrix.ext fun a b => by
        obtain ⟨Q, e⟩ := w035819 (.X (a, b) - .C (Z a b)) X Y
        simpa [w382967, sub_eq_zero] using (e _).symm.trans (hu Q (fun σ a f m => by rw [e, h σ a f m]; simp [w382967]) z z0)
      have := sub_eq_zero.2 ((k 2 two_ne_zero).trans (k 2⁻¹ (inv_ne_zero two_ne_zero)).symm)
      rwa [← sub_mul, ← mul_sub, show v116123 _ 2 - v116123 _ 2⁻¹ = (3 / 2 : ℂ) • ad D'.L ℂ h' by simp only [v116123, inv_inv]; module,
        mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num)] at this
  have n1 : ad D'.L ℂ h' * v083616 α = v083616 α * (v083616 β * ad D'.L ℂ h' * v083616 α) := by
    have := congrArg (· * v083616 α) (lin (1 - v083616 α * v083616 β) (v083616 α * v083616 β) 0 fun σ a f m => by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (v083616 α), (g σ a f m).1, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc _ (v083616 β), e2]
      simp)
    simpa only [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, sub_eq_zero] using this
  obtain ⟨h, w766643⟩ := w492796 D₁.mem (δ := v083616 β * ad D'.L ℂ h' * v083616 α) fun x => by
    generalize v083616 β * ad D'.L ℂ h' * v083616 α = δ at n1
    have : v083616 α * ad D₁.L ℂ (δ *ᵥ x) = v083616 α * (δ * ad D₁.L ℂ x - ad D₁.L ℂ x * δ) := by
      rw [hα, mulVec_mulVec, ← n1, ← mulVec_mulVec, w343292, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, n1, ← hα,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, n1, ← hα, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, e2, one_mul] using congrArg (v083616 β * ·) this
  rw [w766643] at n1
  have c := w237499 _ h h' (w587198 α _ ▸ w088821 (connectedComponentIn_subset _ _ w253539)) (w587198 α _ ▸ c') n1 fun b z => by
    refine (Submodule.span_le (p := LinearMap.ker (ad D'.L ℂ h').mulVecLin)).2 ?_ ((w395428
      (U := D'.w481399 (LinearMap.range α.mulVecLin))).2 fun f => w860166.2 ?_)
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨d, B, -, d0, e, -⟩ := w234091.w404253 x x
      have e' : (vecMulVec B 1).map (Int.cast : ℤ → ℚ) = (d : ℚ) • vecMulVec x (1 : w295602 D'.n ℚ) := Matrix.ext fun s t => by
        simpa [vecMulVec, w684624] using congrFun e s
      have hB := w796401.1 (w663332 (e ▸ Submodule.smul_mem _ _ a : w684624 B ∈ _)) (w343542 α *ᵥ D₁.y₀)
        (w034229.1 (w990276.2 fun _ => LinearMap.mem_range_self _ _))
      have := lin 1 (v083616 (vecMulVec x 1)) _ fun σ a f ⟨w, p, q⟩ => (congrArg (· * _) (one_mul _)).trans (w265582 j (u := 1) (a := 1)
        ⟨d, _, _, d0, e', e', fun N w314287 s t => by
          rw [Pi.one_apply, mul_one]
          simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using w401430 D' _ σ _ w p B hB N s w314287⟩
        (fun _ s t => by simp [one_apply]) q)
      rw [one_mul] at this
      exact funext fun s => by simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using congrFun₂ this s s
    rintro _ ⟨x, rfl⟩
    have := congrArg (· *ᵥ fun i => (x i : ℂ)) z
    simp only [← mulVec_mulVec, w605519 b, zero_mulVec, neg_eq_zero] at this
    rw [show ad D'.L ℂ _ = v083616 (ad D'.L ℚ (α *ᵥ x)) from Matrix.ext fun s t => by simp [ad, Matrix.sum_apply, mulVec, dotProduct]] at this
    exact funext fun s => by simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg f (congrFun this s)
  have z : ad D.L ℂ (v665522 y - v083616 φ *ᵥ v665522 D₁.y₀) * v083616 φ = 0 := by
    rw [w550753, Matrix.sub_mul, ← hφ, v665522, v665522, w758509, w758509, Matrix.smul_mul, Matrix.mul_smul,
      w108612, w108612, sub_eq_zero]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    simpa [Matrix.mul_apply, mulVec, dotProduct, w729349, w343542, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)] using
      congrArg Complex.ofReal (congrFun (w072722.2.2 (Pi.single t 1) trivial).2 s)
  obtain ⟨w, w247127, w187560, w850106⟩ := v113546 (φ := v083616 φ) hφ z (by rw [add_sub_cancel]; exact w088821 (connectedComponentIn_subset _ _ hk.1)) c
  rw [add_sub_cancel] at w850106
  refine ⟨_, w.get, _, fun s => (w247127 _ (w.get_mem s)).imp_left ?_, rfl, fun A Q a q x x0 => ?_⟩
  · rintro ⟨v, e⟩
    rw [e, mulVec_eq_sum]
    exact sum_mem fun t _ => (op_smul_eq_smul (v t) ((v083616 φ)ᵀ t)).symm ▸ Submodule.smul_mem _ (v t) (Submodule.subset_span
      ⟨_, w663332 (u1 ⟨Pi.single t 1, rfl⟩), funext fun r => by simp [v337716, w729349]⟩)
  obtain ⟨B, rfl⟩ : ∃ B, A = φ * B := ⟨ψ * A, ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := w780697 (a v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVecLin_apply, mulVec_mulVec v' ψ, e1, one_mulVec]⟩
  obtain ⟨Q', e⟩ := w035819 Q (v083616 φ * v083616 β) (v083616 α * v083616 B)
  have k : ∀ {X : w427199 D'.n ℂ} {Y : w427199 D₁.n ℂ}, X * v083616 α = v083616 α * Y → v083616 φ * v083616 β * X * (v083616 α * v083616 B) = v083616 φ * Y * v083616 B := fun h => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (v083616 α), h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (v083616 β), e2, Matrix.mul_one]
  rw [List.ofFn_comp' w.get, List.ofFn_get, show 1 + _ + _ = v116123 (ad D.L ℂ (v665522 y)) x by
    simp only [v116123, w063846.v132842, w063846.pm, w063846.w046811, v665522, w758509, _root_.smul_pow, neg_sq, Complex.I_sq]; module, ← w473046 (w187560.2 _).symm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 w187560.1), w850106, w728465, ← Matrix.mul_assoc,
    w473046 (B := ad D₁.L ℂ h) (by rw [w512220, Matrix.add_mul, z, add_zero]; exact (hφ h).symm), ← k (w473046 n1 x), ← e]
  refine hu Q' (fun σ b f m => ?_) x x0
  rw [e, k (g σ b f m).1, ← (g σ b f m).2, Matrix.mul_assoc, ← w728465]
  exact q σ _ (fun z h => f z (w079641 (l1 h))) (((w747348 σ fun z h => f z (w079641 (l1 h))).1 _).2 rfl)

end w581521.w975152.K
