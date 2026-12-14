import P.M59057

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.M
open Matrix w581521.L w581521.w234091 w581521.Z.v080436
open MvPolynomial (eval X aeval)
variable {p n : ℕ} [hp : Fact p.Prime] {D : w063846} {C : D.v410370} {S : w938593 p → (w509195 → w427199 D.n ℤ_[p]) → w427199 D.n ℂ} {u : w938593 p}
  {ρ ρ' : w509195 → w427199 D.n ℤ_[p]} {y : w295602 D.n ℝ} {θ θ' : w295602 D.n ℂ} {b : Finset ℂ}

lemma w144235 (a b : w427199 n ℤ_[p]) : v729306 (a * b) = v729306 a * v729306 b := Matrix.map_mul (f := PadicInt.Coe.ringHom)
omit hp in
lemma w138151 {K ι : Type} [Field K] [Fintype ι] (ν : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (z : ι → K) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ z', (∀ i, ν (z' i - z i) < ε) → ν (eval z' P - eval z P) < η := by
  letI := ν.toNormedField
  obtain ⟨ε, e, k⟩ := Metric.continuous_iff.1 P.continuous_eval z η h
  exact ⟨ε, e, fun z' a => (dist_eq_norm _ _).symm.trans_lt (k z' ((dist_pi_lt_iff e).2 fun i => (dist_eq_norm _ _).trans_lt (a i)))⟩
lemma w131021 {σ : w509195} (h : σ ∈ u.G b) : σ ∈ u.G ∅ := ⟨h.1, h.2.1, by simp⟩
lemma w127612 (r : u.v208099 ∅ ρ) (a : u.w123946 b) : u.v208099 b ρ := ⟨a, r.2.1, fun σ s τ t => r.2.2.1 σ (w131021 s) τ (w131021 t),
  fun ε e => (r.2.2.2 ε e).imp fun _ h => ⟨h.1, fun σ s => h.2 σ (w131021 s)⟩⟩
lemma w707367 (r : u.v208099 ∅ ρ) (j : ℕ) : ∃ b, u.w123946 b ∧ ∀ σ ∈ u.G ∅, (∀ a ∈ b, σ a = a) → w293067 j (ρ σ) = 1 :=
  (r.2.2.2 _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-j : ℤ))).imp fun _ h => ⟨h.1, fun σ s f =>
    (w205480.2 fun k k' => (h.2 σ s f k k').le).trans (map_one _)⟩
omit hp in
lemma w343873 {g : w427199 D.n ℂ} (i : IsUnit g) (a : w954675 D.L g) (e : g * ad D.L ℂ θ = ad D.L ℂ θ' * g) : θ' = g *ᵥ θ :=
  w304938 D.mem (i.mul_right_cancel (e.symm.trans (a θ)))
lemma w107538 (s : w476154 S) (r : u.v208099 ∅ ρ) (a : ∀ σ ∈ u.G ∅, w954675 D.L (ρ σ)) : ∃ θ, S u ρ = ad D.L ℂ θ := by
  have w501216 : ∀ {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (A : w427199 D.n R) i k l, ev j ((mvPolynomialX _ _ _ * ad D.L _ (Pi.single i 1) -
      ad D.L _ (mvPolynomialX _ _ _ *ᵥ Pi.single i 1) * mvPolynomialX _ _ _ : w427199 D.n _) k l) A =
      (A * ad D.L R (Pi.single i 1) - ad D.L R (A *ᵥ Pi.single i 1) * A) k l := fun j A i k l => by
    change (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix _ k l = _
    have : (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix (mvPolynomialX _ _ _) = A :=
      Matrix.ext fun k l => MvPolynomial.eval₂Hom_X' j (fun i : Fin D.n × Fin D.n => A i.1 i.2) (k, l)
    rw [map_sub, map_mul, map_mul, w600122, w600122, w101144, w979631, this]
  have w456038 : ∀ i, ad D.L ℂ (S u ρ *ᵥ Pi.single i 1) = S u ρ * ad D.L ℂ (Pi.single i 1) - ad D.L ℂ (Pi.single i 1) * S u ρ := fun i =>
    (sub_eq_zero.1 (Matrix.ext fun k l => by
      have t := s.loc u ∅ ρ _ r (fun σ m => (w501216 _ _ i k l).trans (congrFun (congrFun (sub_eq_zero.2
        (w883293 PadicInt.Coe.ringHom (a σ m) _)) k) l)) 2
      generalize S u ρ = Θ at t ⊢
      have e : ∀ A B E : w427199 D.n (Polynomial ℂ), ∀ x : Polynomial ℂ, (1 + x • A) * E - (E + x • B) * (1 + x • A) =
          x • (A * E - E * A - B) - x ^ 2 • (B * A) := fun A B E x => by
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      rw [w501216, show ∑ i ∈ Finset.range 2, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C) =
        1 + (Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix Θ by simp [Finset.sum_range_succ], add_mulVec, one_mulVec, smul_mulVec, w512220, w758509,
        e, ← w979631 Polynomial.C, ← w101144, ← w600122, ← w600122, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at t
      exact (Polynomial.coeff_C_zero.symm.trans (Polynomial.coeff_X_mul _ 0).symm).trans
        (Polynomial.X_pow_dvd_iff.1 ((dvd_sub_left (dvd_mul_right _ _)).1 t) 1 one_lt_two))).symm
  refine w492796 D.mem fun x => ?_
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, w963047, w758509, w456038, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
omit hp in
lemma w833574 {A : w427199 n ℤ} {α : w427199 n ℚ} {q : ℚ} (q0 : q ≠ 0) (h : w277309 A = q • α) : A.det = 0 ↔ α.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), Int.cast_det, show A.map _ = q • α from h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ q0)]
lemma w783540 (fn : w365847) {σ : w509195} {α : w427199 D.n ℚ} {A : w427199 D.n ℤ} {q : ℚ} (hA : w277309 A = q • α) (i : D.Hom D α) {a a' : w427199 D.n ℤ_[p]}
    (m : w704268 C σ y y a) (m' : w704268 C σ (w343542 α *ᵥ y) (w343542 α *ᵥ y) a') :
    ∃ β B, w277309 B = q • β ∧ D.Hom D β ∧ w343542 α *ᵥ y = w343542 β *ᵥ y ∧ a' * v116123 A = v116123 B * a := by
  obtain ⟨w, k, r⟩ := mk_iff.1 m
  obtain ⟨w', k', r'⟩ := mk_iff.1 m'
  obtain ⟨v, k₁, o⟩ := C.inv _ _ _ _ k
  obtain ⟨β, j, ⟨d, A₀, B₀, d0, h1, h2, l⟩, e⟩ := fn D D C C σ α y y _ w w' i k k'
  have c : w966720 w := (C.wf _ _ _ _ k).2.2.2.1
  have c' : w966720 w' := (C.wf _ _ _ _ k').2.2.2.1
  have e1 := w254000 l
  rw [w001372 w' fun _ => A₀, w001372 (fun _ => B₀) w, w302944, w302944, w277309, w277309, h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    v745273 d0] at e1
  have e2 : v080706 (fun N => w' N * A) = w693447 (q • β) * v080706 w := by
    rw [w001372 w' fun _ => A, w302944, hA, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, e1]
  obtain ⟨B, hB⟩ := w490111 ((c'.mul (.const A)).mul (C.wf _ _ _ _ k₁).2.2.2.1) (β := q • β) (by
    rw [w001372 (fun N => w' N * A) v, e2, mul_assoc, ← w001372, w254000 (v := fun _ => 1) fun N p => w641549 (o N p), w762015, mul_one])
  rw [hB, ← w302944, ← w001372] at e2
  exact ⟨β, B, hB.symm, j, e, w915738 fun j => by
    rw [map_mul, map_mul, r, r', w228847, w228847, ← map_mul, ← map_mul]
    exact w014140.1 ((w545402 (c'.mul (.const A)) ((w966720.const B).mul c)).2 e2 _ v424999)⟩
lemma w759457 (fn : w365847) (s : w476154 S) {q : ℕ} {α : w427199 D.n ℚ} (h : w933418.w940399 D D q α) (v : Val C S u y θ) (v' : Val C S u (w933418.v159054 α y) θ') :
    θ' = α.map (Rat.castHom ℂ) *ᵥ θ := by
  classical
  obtain ⟨q0, i, α', -, -, e, d⟩ := h
  obtain ⟨⟨m, -⟩, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  have w087246 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  obtain ⟨A, hA⟩ : ∃ A : w427199 D.n ℤ, w277309 A = (q : ℚ) • α := ⟨fun i j => (q * α i j).num, Matrix.ext fun i j =>
    Rat.coe_int_num_of_den_eq_one (d i j).1⟩
  have a0 := (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨K, hK⟩ := w964983.P.v818318 (D := w964983.P.w744003 m)
  have w236842 : ∀ β B, w277309 B = (q : ℚ) • β → D.Hom D β → β.det ≠ 0 → ∀ i j, |(B i j : ℝ)| ≤ q * (K * (1 + ‖w343542 β *ᵥ y‖)) :=
    fun β B h j z k l => by
    have : (B k l : ℝ) = q * w343542 β k l := by simpa [w343542] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h k) l)
    rw [this, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hK (w343542 β) ⟨(((Rat.castHom ℝ).map_det β).symm.trans_ne ((map_ne_zero _).2 z)).isUnit,
      (w381899 j :)⟩ k l).1 q.cast_nonneg
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q * (K * (1 + ‖w343542 α *ᵥ y‖)) + q * (K * (1 + ‖w343542 α *ᵥ y‖))) (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨b, w747348, w583709⟩ := w707367 r N
  obtain ⟨b', w462446, w810668⟩ := w707367 r' N
  have al : u.w123946 (b ∪ b') := fun a h => (Finset.mem_union.1 h).elim (w747348 a) (w462446 a)
  have c := s.w358394 u _ ρ ρ' (v729306 (v116123 A)) (w127612 r al) (w127612 r' al) fun σ g => by
    obtain ⟨β, B, h, j, e1, e2⟩ := w783540 fn hA i (k σ (w131021 g)) (k' σ (w131021 g))
    have z : β.det ≠ 0 := fun z => a0 ((w833574 w087246 hA).1 (by
      have := congrArg det e2
      rwa [det_mul, det_mul, v116123, ← RingHom.map_det, ← RingHom.map_det, (w833574 w087246 h).2 z, map_zero, zero_mul,
        ((isUnit_iff_isUnit_det _).1 (w101371 (k' σ (w131021 g))).1).mul_right_eq_zero, eq_intCast, Int.cast_eq_zero] at this))
    have := congrArg (w293067 N) e2
    rw [map_mul, map_mul, w583709 σ (w131021 g) fun a h => g.2.2 a (Finset.mem_union_left _ h),
      w810668 σ (w131021 g) fun a h => g.2.2 a (Finset.mem_union_right _ h), one_mul, mul_one, w228847, w228847] at this
    obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun k l => Int.eq_zero_of_abs_lt_dvd (w014140.2 this k l) (by
      have := ((abs_sub _ _).trans (add_le_add (w236842 _ _ hA i a0 k l) (e1 ▸ w236842 _ _ h j z k l :))).trans_lt hN
      exact_mod_cast this))
    rw [← w144235, ← w144235, e2]
  rw [t, t', show (v729306 (v116123 A)).map u.j = (q : ℂ) • α.map (Rat.castHom ℂ) from Matrix.ext fun k l =>
    (map_intCast (u.j.comp PadicInt.Coe.ringHom) _).trans (by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hA k) l)), smul_mul_assoc, mul_smul_comm] at c
  exact w343873 (((isUnit_iff_isUnit_det α).2 a0.isUnit).map (Rat.castHom ℂ).mapMatrix) (w883293 _ i.1)
    (smul_right_injective _ (Nat.cast_ne_zero.2 q0.ne') c)
lemma w896142 (s : w476154 S) {u' : w938593 p} {τ : w509195} {y' : w295602 D.n ℝ} {a : w427199 D.n ℤ_[p]} (i : v463352 u u' τ) (m : w704268 C τ y y' a)
    (v : Val C S u y θ) (v' : Val C S u' y' θ') : θ' = (v729306 a).map u'.j *ᵥ (τ.toRingHom ∘ θ) := by
  obtain ⟨-, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  obtain ⟨b, m', e⟩ := w104479 m
  have e' : ∀ c, a * (b * c) = c := fun c => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have r1 : u'.v208099 ∅ fun σ => b * (ρ' σ * a) := ⟨r'.1, by simp only [r'.2.1, one_mul, e], fun σ g σ' g' => by
    simp only [r'.2.2.1 σ g σ' g', mul_assoc, e'], fun ε p => (w941031 p).elim fun j q => (w707367 r' j).imp fun c h => ⟨h.1, fun σ g f =>
      q _ _ (by rw [map_mul, map_mul, h.2 σ g f, one_mul, ← map_mul, e])⟩⟩
  have c := s.w358394 u' ∅ _ ρ' (v729306 a) r1 r' fun σ _ => by rw [← w144235, ← w144235, e']
  rw [s.nat u u' τ.toRingHom ∅ ∅ ρ _ i.1 (fun a => (i.2 a).2) r r1 fun σ g σ' g' h => w956600
    ((show τ⁻¹ * (σ' * τ) = σ from RingEquiv.ext fun z => τ.symm_apply_eq.2 (h ⟨z, trivial⟩ ⟨_, trivial⟩ rfl)) ▸
      v935861 (v935861 m (k' σ' g')) m' :) (k σ g), t, t', show (ad D.L ℂ θ).map τ.toRingHom = _ from w600122 τ.toRingHom θ] at c
  exact w343873 ((w101371 m).1.map (u'.j.comp PadicInt.Coe.ringHom).mapMatrix) (w883293 (u'.j.comp PadicInt.Coe.ringHom) (w101371 m).2) c

omit hp in
theorem w130528 : w897604 := fun fn _ rep inr w365027 D C p _ S s => by
  have ex : ∀ (u : w938593 p) y, v542217 C u.K y → ∃ θ, Val C S u y θ := fun u y h => by
    obtain ⟨ρ, k, r⟩ := (rep D C p).2.2 _ y h
    have r' : u.v208099 ∅ ρ := ⟨by simp [w938593.w123946], r.1, fun σ g τ g' => r.2.1 σ g.2.1 τ g'.2.1, fun ε e =>
      (r.2.2 ε e).imp fun b h => ⟨h.1, fun σ g => h.2 σ g.2.1⟩⟩
    exact (w107538 s r' fun σ g => (w101371 (k σ g.2.1)).2).imp fun θ e => ⟨h, ρ, fun σ g => k σ g.2.1, r', e⟩
  refine ⟨fun u y h => existsUnique_of_exists_of_unique (ex u y h) fun θ θ' ⟨_, ρ, k, r, t⟩ ⟨_, ρ', k', r', t'⟩ => w304938 D.mem ?_,
    fun Q i => ⟨fun u u' τ y y' θ θ' a j m n v v' => ?_, fun u j α y θ θ' h n v v' => ?_, fun u y θ c η ⟨m, ρ, k, r, t⟩ n w512593 => ?_⟩⟩
  · simpa [t, t'] using s.w358394 u ∅ ρ ρ' 1 r r' fun σ g => by rw [w956600 (k σ g) (k' σ g), one_mul, mul_one]
  · rw [w896142 s j m v v', n Q i, ← w468006]; rfl
  · rw [w759457 fn s h v v', n Q i]
  obtain ⟨π, hπ⟩ := (w447472 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (w304938 D.mem))
  obtain ⟨P, hP⟩ : ∃ P : w704041 D.n ℂ, ∀ θ, eval (fun i => ad D.L ℂ θ i.1 i.2) P = aeval θ Q :=
    ⟨aeval (fun l => ∑ i, X i * .C (π (single i.1 i.2 1) l)) Q, fun θ => (w468006 _ _ _).trans (congrArg (aeval · Q) (funext fun l => by
      refine Eq.trans ?_ (congrFun ((congrArg π (matrix_eq_sum_single _).symm).trans (LinearMap.congr_fun hπ θ)) l)
      simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fintype.sum_prod_type, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrFun ((π.map_smul _ _).symm.trans
        (congrArg π ((smul_single _ _ _ _).trans (congrArg _ (mul_one _))))) l))⟩
  obtain ⟨ε, e0, he⟩ := w138151 u.v.ν P (fun i => ad D.L ℂ θ i.1 i.2) w512593
  obtain ⟨η', e1, h1⟩ := s.w138151 u ∅ ρ r ε e0
  obtain ⟨ε', e2, h2⟩ := w365027 D C p u.v y c η' m.1 n e1
  refine ⟨ε', e2, fun y' θ' v h => ?_⟩
  obtain ⟨γ, g, h3⟩ := h2 y' v.1.1 h
  obtain ⟨θ₁, v₁⟩ := ex u (v089970 γ y') ⟨w308752 g v.1.1, v.1.2.1, fun i j => (w772619 (w031811 (w462446 C) g v.1.1) j i).symm ▸ v.1.2.2 i j⟩
  have q := w759457 (α := w933418.w277309 γ.1) fn s ⟨one_pos, (w287438 g).2.2, _, (w287438 (inv_mem g)).2.2, (w619373 γ).2, (w619373 γ).1, fun i j =>
    ⟨by simp, by simp [w430843]⟩⟩ v ((w442933 γ y').symm ▸ v₁ :)
  obtain ⟨-, ρ₁, k₁, r₁, t₁⟩ := v₁
  rw [← (inr D C p).1 γ g Q i _ (Rat.castHom ℂ) θ', ← q, ← hP, ← hP]
  exact he _ fun i => by simpa only [t, t₁, Matrix.sub_apply] using h1 ρ₁ r₁ (fun σ g => h3 σ _ _ g.1 (k σ g) (k₁ σ g)) i.1 i.2

end w581521.w245920.M
