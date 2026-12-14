import P.M23200

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix w174642.B
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR w217070 v804937 v972529 w129794 v458626 w347176 w145811)
open w810138.w047994 (w293067 w343131 w696348 w828437 w944662 w628060 w904567 w842521 w069599)
variable {g n N : ℕ} {L : w148367 n}
def w534253 {R : Type} [CommRing R] (b : Fin n → v460876 g ℤ) (w : v460876 g R) (u : w427199 n R) : Prop :=
  ∀ x, w * v153280 R b x = v153280 R b (u *ᵥ x) * w
def w283547 (N : ℕ) : w427199 n ℤ →+* w427199 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem w138662 {A B : w427199 n ℤ} : w217210 N A B ↔ w283547 N A = w283547 N B :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
section
variable {b : Fin n → v460876 g ℤ}
section
variable {R : Type} [CommRing R] {w w' : v460876 g R} {u u' : w427199 n R}
theorem w534253.v122109 : w534253 b (1 : v460876 g R) 1 := fun x => by rw [one_mulVec, one_mul, mul_one]
theorem w534253.mul (a' : w534253 b w' u') (a : w534253 b w u) : w534253 b (w' * w) (u' * u) := fun x => by
  rw [mul_assoc, a, ← mul_assoc, a', mulVec_mulVec, mul_assoc]
theorem v745273 (i : w * w' = 1) {A B : v460876 g R} (e : A * w = B * w) : A = B := by
  rw [← mul_one A, ← i, ← mul_assoc, e, mul_assoc, i, mul_one]
theorem w534253.v584265 (j : Function.Injective (v153280 R b)) (i : w * w' = 1) (a : w534253 b w u) (a' : w534253 b w u') : u = u' :=
  w604243 fun x => j (v745273 i ((a x).symm.trans (a' x)))
theorem w534253.w059037 (h : v574918 L b) (j : Function.Injective (v153280 R b)) (i : w * w' = 1) (a : w534253 b w u) (x : w295602 n R) :
    u * ad L R x = ad L R (u *ᵥ x) * u := w604243 fun z => j (v745273 i (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← a, h.w059037, h.w059037, mul_sub, sub_mul, mul_assoc, mul_assoc, ← a, ← a, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← a, ← a]))
theorem w534253.map {S : Type} [CommRing S] (f : R →+* S) (a : w534253 b w u) : w534253 b (w.map f) (u.map f) := fun x => by
  refine LinearMap.congr_fun (f := LinearMap.mulLeft S (w.map f) ∘ₗ v153280 S b)
    (g := LinearMap.mulRight S (w.map f) ∘ₗ v153280 S b ∘ₗ (u.map f).mulVecLin) ((Pi.basisFun S _).ext fun i => ?_) x
  have := congrArg (·.map f) (a (Pi.single i 1))
  have e : f ∘ Pi.single i 1 = Pi.basisFun S _ i := funext fun j => by by_cases q : j = i <;> simp [q]
  simp only [Matrix.map_mul, w230028] at this
  rw [show f ∘ (u *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec u _), e] at this
  exact this
end
theorem w534253.v040221 {w : v460876 g ℤ} {u : w427199 n ℤ} (a : w534253 b w u) (N : ℕ) : w534253 b (w293067 N w) (w283547 N u) := a.map (Int.castRingHom (ZMod N))
theorem w477643 {w : v460876 g ℤ} {u : w427199 n ℤ} :
    w534253 b (w293067 N w) (w283547 N u) ↔ ∀ a, w217070 N (w * v153280 ℤ b a) (v153280 ℤ b (u *ᵥ a) * w) := by
  have e : ∀ a, w293067 N (v153280 ℤ b a) = v153280 (ZMod N) b (Int.castRingHom _ ∘ a) := w230028 _
  have e' : ∀ a, Int.castRingHom (ZMod N) ∘ (u *ᵥ a) = w283547 N u *ᵥ (Int.castRingHom _ ∘ a) := fun a =>
    funext ((Int.castRingHom _).map_mulVec u a)
  simp only [w343131, map_mul, e, e']
  refine ⟨fun h a => h _, fun h x => ?_⟩
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  exact (show Int.castRingHom _ ∘ a = x from funext ha) ▸ h a
theorem w001139 {w : v460876 g ℤ} {u : w427199 n ℤ} : w534253 b (w293067 N w) (w283547 N u) ↔
    ∀ a A B, v886128 A = v153280 ℚ b (w684624 a) → v886128 B = v153280 ℚ b (w684624 (u *ᵥ a)) → w217070 N (w * A) (B * w) :=
  w477643.trans ⟨fun h a A B p q => by rw [w423111 (p.trans (w608722 a).symm), w423111 (q.trans (w608722 _).symm)]; exact h a,
    fun h a => h a _ _ (w608722 a) (w608722 _)⟩
theorem v574918.w564908 (h : v574918 L b) (w : v460876 g ℤ) (k : ℤ) :
    ∃ u : w427199 n ℤ, ∀ a, v153280 ℤ b (u *ᵥ a) * w = w * v153280 ℤ b a * (k • -(J (Fin g) ℤ * (wᵀ * J (Fin g) ℤ * w))) := by
  have s : ∀ A, w238469 A → w238469 (w * A * -(J (Fin g) ℤ * wᵀ * J (Fin g) ℤ)) := fun A a => by
    have j := J_squared (Fin g) ℤ
    unfold w238469 at *
    simp only [transpose_mul, transpose_neg, transpose_transpose, J_transpose]
    generalize J (Fin g) ℤ = Q at *
    linear_combination (norm := noncomm_ring) Q * w * Q * a * Q * wᵀ * Q - Q * w * Q * Aᵀ * j * wᵀ * Q - Q * w * j * A * Q * wᵀ * Q
  choose c hc using fun j => h.w020667 _ ((w660852 g ℤ).smul_mem k (s _ (h.sp j)))
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [show (of fun i j => c j i) *ᵥ x = ∑ j, x j • c j from funext fun k => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, show v153280 ℤ b x = ∑ i, x i • b i from rfl, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  exact smul_comm _ _ _
theorem v574918.v498200 (h : v574918 L b) (β : w467740 g) : ∃ u, w534253 b β.1 u := (h.w564908 β.1 1).imp fun u a x => by
  rw [a, SymplecticGroup.mem_iff'.1 β.2, J_squared, neg_neg, one_smul, mul_one]
end

def w842049 (σ : ℂ ≃+* ℂ) (τ τ' : w300491 g) (w : ℕ → v460876 g ℤ) : Prop := ∃ τ₁ v, ∃ β : w467740 g, w810138.w180751 σ τ τ₁ v ∧ τ' = w810138.v089970 β.1 τ₁ ∧
  ∀ N, 0 < N → w293067 N (w N) = w293067 N (β.1 * v N)
section
variable (w079641 : v972529) (c0 : v458626) (w969539 : w347176) (w120277 : w145811) {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : w300491 g} {w w' : ℕ → v460876 g ℤ}
theorem w842049.w555095 (h : w842049 σ τ τ' w) {N' : ℕ} (p : 0 < N') (d : N ∣ N') : w293067 N (w N) = w293067 N (w N') := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  rw [e N (Nat.pos_of_dvd_of_pos d p), w343131.1 (w628060 d (w343131.2 (e N' p))), map_mul, map_mul, w343131.1 (m.w555095 N N' p d)]
theorem w842049.v490912 (h : w842049 σ τ τ' w) (p : 0 < N) : ∃ k : ℤ, w293067 N ((w N)ᵀ * J (Fin g) ℤ * w N) = k • w293067 N (J (Fin g) ℤ) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨k, -, q⟩ := m.mul N p
  have t : w293067 N (w N)ᵀ = w293067 N (β.1 * v N)ᵀ := congrArg transpose (e N p)
  refine ⟨k, ?_⟩
  rw [← map_zsmul, ← w343131.1 q, map_mul, map_mul, t, e N p, ← map_mul, ← map_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) (v N)ᵀ * SymplecticGroup.mem_iff'.1 β.2 * v N
include w120277 in
theorem w842049.v764731 (h : w842049 σ τ τ' w) (p : 0 < N) {x : w300491 g} (t : x ∈ w499241 g) : ∃ x' v, w842049 σ x x' v ∧ w293067 N (v N) = w293067 N (w N) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨x', v', m', q⟩ := w120277 g σ _ _ v m N p x t
  exact ⟨_, fun N => β.1 * v' N, ⟨x', v', β, m', rfl, fun _ _ => rfl⟩, by rw [e N p, map_mul, map_mul, w343131.1 q]⟩
include w079641
theorem w842049.v509008 (h : w842049 σ τ τ' w) : τ ∈ w499241 g ∧ τ' ∈ w499241 g :=
  let ⟨_, _, β, m, e, _⟩ := h; ⟨m.src, e ▸ w810138.w047994.w893910 w079641 β m.tgt⟩
theorem w842049.v376620 (m : w810138.w180751 σ τ τ' w) : w842049 σ τ τ' w :=
  ⟨τ', w, 1, m, (w810138.w047994.v834731 w079641 τ').symm, fun _ _ => congrArg _ (one_mul _).symm⟩
include c0
include w969539 in
theorem w195029 (t : τ ∈ w499241 g) : w842049 (RingEquiv.refl ℂ) τ τ' w ↔
    ∃ β : w467740 g, τ' = w810138.v089970 β.1 τ ∧ ∀ N, 0 < N → w293067 N (w N) = w293067 N β.1 := by
  have m := (w969539 g).2 1 τ t (.inl (w696348 _ _))
  rw [w810138.w047994.v834731 w079641] at m
  refine ⟨fun ⟨x, v, β, m', e, q⟩ => ?_, fun ⟨β, e, q⟩ => ⟨τ, _, β, m, e, fun N p => (q N p).trans (congrArg _ (mul_one _).symm)⟩⟩
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m).2 1 x v ((w810138.w047994.v834731 w079641 τ).symm ▸ m')
  refine ⟨β * δ, e.trans (w810138.w047994.w963817 w079641 _ _ t).symm, fun N p => ?_⟩
  have := w343131.1 (r N p)
  rw [OneMemClass.coe_one, mul_one, mul_one] at this
  rw [q N p, map_mul, this, ← map_mul]; rfl
include w120277
theorem w842049.v308409 (h : w842049 σ τ τ' w) : ∃ w', w842049 σ.symm τ' τ w' ∧ ∀ N, 0 < N → w293067 N (w' N) * w293067 N (w N) = 1 := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨v', m', q⟩ := (c0 g _ _ _ _ m).1
  obtain ⟨y, v'', m'', -⟩ := w120277 g _ _ _ _ m' 1 one_pos _ (w810138.w047994.w893910 w079641 β m.tgt)
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m').2 β y v'' m''
  refine ⟨fun N => δ⁻¹.1 * v'' N, ⟨_, v'', δ⁻¹, m'', (w810138.w047994.w107979 w079641 δ m.src).symm, fun _ _ => rfl⟩, fun N p => ?_⟩
  rw [e N p, ← map_mul, mul_assoc, ← mul_assoc (v'' N), map_mul, map_mul, w343131.1 (r N p), ← map_mul, ← map_mul, mul_assoc,
    ← mul_assoc, w069599, one_mul, w343131.1 (q N p).1, map_one]
theorem w842049.v791575 (h : w842049 σ τ τ' w) (p : 0 < N) : ∃ z, w293067 N (w N) * z = 1 :=
  let ⟨_, _, q⟩ := h.v308409 w079641 c0 w120277; ⟨_, mul_eq_one_comm.1 (q N p)⟩
theorem w842049.w564908 {b : Fin n → v460876 g ℤ} (l : v574918 L b) (h : w842049 σ τ τ' w) :
    ∃ u : ℕ → w427199 n ℤ, ∀ N, 0 < N → w534253 b (w293067 N (w N)) (w283547 N (u N)) := by
  obtain ⟨w', h', q⟩ := h.v308409 w079641 c0 w120277
  have : ∀ N, 0 < N → ∃ u, w534253 b (w293067 N (w N)) (w283547 N u) := fun N p => by
    obtain ⟨k, e⟩ := h'.v490912 p
    refine (l.w564908 (w N) k).imp fun u a => w477643.2 fun x => w343131.2 ?_
    have t : w293067 N (w N)ᵀ * w293067 N (w' N)ᵀ = 1 := (transpose_mul _ _).symm.trans ((congrArg transpose (q N p)).trans transpose_one)
    rw [a, map_mul _ (_ * _), map_zsmul, map_neg, map_mul _ (J _ _), smul_neg, ← mul_smul_comm, map_mul _ (_ * J _ _),
      map_mul _ _ (J _ _), ← smul_mul_assoc, ← mul_smul_comm, ← e, map_mul _ (_ * J _ _), map_mul _ _ (J _ _), ← mul_assoc (w293067 N (w N)ᵀ),
      ← mul_assoc (w293067 N (w N)ᵀ), t, one_mul, mul_assoc _ _ (w293067 N (w N)), q N p, mul_one, ← map_mul _ (J _ _), J_squared, map_neg,
      neg_neg, map_one, mul_one]
  choose! u hu using this
  exact ⟨u, hu⟩
include w969539
theorem w842049.mul (h : w842049 σ τ τ' w) (h' : w842049 σ' τ' τ'' w') : w842049 (σ.trans σ') τ τ'' fun N => w' N * w N := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨y, v', β', m', rfl, e'⟩ := h'
  obtain ⟨z, v₃, m₃, -⟩ := w120277 g _ _ _ _ m' 1 one_pos _ m.tgt
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m₃).2 β y v' m'
  refine ⟨z, _, β' * δ, (w969539 g).1 _ _ _ _ _ _ _ m m₃, (w810138.w047994.w963817 w079641 _ _ m₃.tgt).symm, fun N p => ?_⟩
  rw [map_mul, e N p, e' N p, ← map_mul, mul_assoc, ← mul_assoc (v' N), map_mul, map_mul, w343131.1 (r N p), ← map_mul, ← map_mul,
    mul_assoc, ← mul_assoc]
  rfl
end

section
variable {D : w063846} {b : Fin D.n → v460876 g ℤ} {π : w300491 g → w295602 D.n ℝ} (w079641 : v972529) (h : w558391 D b π)
include w079641 h
theorem w558391.v089970 {β : w467740 g} {γ : w473129 D.n} (a : w534253 b β.1 γ.1) {τ : w300491 g} (t : τ ∈ w499241 g) : π (w810138.v089970 β.1 τ) = v089970 γ (π τ) := by
  have i : toR (v886128 β.1) * toR (v886128 β⁻¹.1) = 1 := by
    rw [← w229953, ← w810138.w047994.w231131, w842521, w810138.w047994.w545080]; exact map_one (Rat.castHom ℝ).mapMatrix
  have := (((w079641 g).2.2.2 _ ((w079641 g).2.1 β).1).2 τ t).2.1
  have a' : toR (v886128 β.1) * v153280 ℝ b (π τ) = v153280 ℝ b (w581521.v089970 γ (π τ)) * toR (v886128 β.1) := by
    rw [toR, w978149]; exact a.map (Int.castRingHom ℝ) _
  rw [← (w079641 g).1, h.w040329 _ t, h.w040329 _ (w810138.w047994.w893910 w079641 β t), inv_eq_right_inv i, mul_smul_comm, a', smul_mul_assoc, mul_assoc, i,
    mul_one] at this
  exact h.w843041 (smul_right_injective _ two_ne_zero this)
theorem w558391.w508400 (β : w467740 g) : ∃ γ : w473129 D.n, w323984 D.L D.y₀ γ ∧ w534253 b β.1 γ.1 := by
  obtain ⟨u, a⟩ := h.v498200 β
  obtain ⟨u', a'⟩ := h.v498200 β⁻¹
  let γ : w473129 D.n := ⟨u, u', w534253.v584265 h.inj (mul_one 1) (w842521 β ▸ a.mul a') .v122109,
    w534253.v584265 h.inj (mul_one 1) (w069599 β ▸ a'.mul a) .v122109⟩
  refine ⟨γ, ⟨a.w059037 h.tov574918 h.inj (w842521 β), Set.Subset.antisymm ?_ fun x m => ?_⟩, a⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    exact h.v089970 w079641 (γ := γ) a t ▸ h.bij.1 (w810138.w047994.w893910 w079641 β t)
  · obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    have t' := w810138.w047994.w893910 w079641 β⁻¹ t
    exact ⟨_, h.bij.1 t', by rw [← h.v089970 w079641 (γ := γ) a t', w810138.w047994.w303234 w079641 β t]⟩
theorem w558391.w217802 (l1 : v804937) {γ : w473129 D.n} (a : w323984 D.L D.y₀ γ) : ∃ β : w467740 g, w534253 b β.1 γ.1 :=
  (h.v905798 l1 w079641 a).imp fun β q x => w423111 (by
    rw [w810138.w047994.w231131, w810138.w047994.w231131, w608722, w608722, ← q]
    exact congrArg (fun y => v153280 ℚ b y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm))
theorem w558391.w115587 {a : w295602 D.n ℚ} (z : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 a = 0) : a = 0 := by
  have k : ∀ Y, w472213 Y → Y * v153280 ℚ b a = v153280 ℚ b a * Y := fun Y ⟨_, τ, t, e⟩ => w103315 (by
    rw [w229953, w229953, ← e, h.w040329 τ t, w746477, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero, ← smul_sub, ← h.w059037,
      z _ (h.bij.1 t), map_zero, smul_zero])
  refine h.w843041 ((w105234 (h.w154094 a) fun e e0 => ?_).trans (map_zero _).symm)
  have k' := fun t => k _ (v729306 w079641 e t)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k'
  refine smul_right_injective _ (r := e ⬝ᵥ e) (mt dotProduct_self_eq_zero.1 e0) ?_
  beta_reduce
  linear_combination (norm := module) (4 : ℚ)⁻¹ • ((2 : ℚ) • k' 0 - k' 1 - k' (-1))
end

def w943200 {D : w063846} (b : Fin D.n → v460876 g ℤ) (π : w300491 g → w295602 D.n ℝ) : D.w704268 := fun σ x x' u => w217210 3 (u 3) 1 ∧
  ∃ τ τ' w, w842049 σ τ τ' w ∧ x = π τ ∧ x' = π τ' ∧ ∀ N, 0 < N → w534253 b (w293067 N (w N)) (w283547 N (u N))
theorem w776697 {D : w063846} {b : Fin D.n → v460876 g ℤ} {π : w300491 g → w295602 D.n ℝ} {T : w494702 D} :
    w799837 (v153280 ℚ b) π T ↔ ∀ σ x x' u, T.w180751 σ x x' u ↔ w943200 b π σ x x' u :=
  forall₄_congr fun _ _ _ _ => iff_congr .rfl (and_congr_right fun _ =>
    ⟨fun ⟨τ, τ', v, β, m, p, q, r⟩ => ⟨τ, _, fun N => β.1 * v N, ⟨τ', v, β, m, rfl, fun _ _ => rfl⟩, p, q,
      fun N a => w001139.2 (r N a)⟩,
    fun ⟨τ, _, _, ⟨τ', v, β, m, e, s⟩, p, q, r⟩ => ⟨τ, τ', v, β, m, p, e ▸ q, fun N a => w001139.1 (s N a ▸ r N a)⟩⟩)

theorem w606828 (l1 : v804937) (w079641 : v972529) (c0 : v458626) (w969539 : w347176) (w120277 : w145811) (lv : F.w249175) : w334258 := fun g D _ π s => by
  obtain ⟨b, rfl, h⟩ := w326895 s
  have un : ∀ {σ} {τ τ' : w300491 g} {w N u u'}, w842049 σ τ τ' w → 0 < N → w534253 b (w293067 N (w N)) u → w534253 b (w293067 N (w N)) u' → u = u' :=
    fun e p a a' => let ⟨_, i⟩ := e.v791575 w079641 c0 w120277 p; a.v584265 (h.w271788 p) i a'
  have co : ∀ {σ} {τ τ' : w300491 g} {w} {u : ℕ → w427199 D.n ℤ}, w842049 σ τ τ' w → (∀ N, 0 < N → w534253 b (w293067 N (w N)) (w283547 N (u N))) →
      ∀ N N', 0 < N' → N ∣ N' → w283547 N (u N) = w283547 N (u N') := fun e a N N' p d =>
    have q := Nat.pos_of_dvd_of_pos d p
    un e q (a N q) ((e.w555095 p d).symm ▸ w477643.2 fun x => w628060 d (w477643.1 (a N' p) x))
  refine ⟨⟨w943200 b π, ?_, fun y m₀ y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, w776697.2 fun _ _ _ _ => .rfl, fun σ τ τ' v m c => ?_⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    refine ⟨h.bij.1 (e.v509008 w079641).1, h.bij.1 (e.v509008 w079641).2, c, fun N N' p d => w138662.2 (co e a N N' p d), fun N p x => ⟨?_, fun z i => ?_⟩⟩
    · obtain ⟨_, i⟩ := e.v791575 w079641 c0 w120277 p
      have z : ∀ x, w283547 N (ad D.L ℤ x) = ad D.L (ZMod N) (Int.castRingHom _ ∘ x) := fun x => by
        ext p q; simp [w283547, ad, Matrix.sum_apply, -zsmul_eq_mul]
      rw [w138662, map_mul, map_mul, z, z, (a N p).w059037 h.tov574918 (h.w271788 p) i]
      exact congrArg (fun y => ad D.L _ y * _) (funext fun i => ((Int.castRingHom _).map_mulVec (u N) x i).symm)
    · obtain rfl : x = 0 := funext fun i => Int.cast_eq_zero.1 (congrFun (h.w115587 w079641 z) i)
      simp
  · rintro ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨β, rfl, q⟩ := (w195029 w079641 c0 w969539 (e.v509008 w079641).1).1 e
    obtain ⟨γ, p, t⟩ := h.w508400 w079641 β
    have k : ∀ N, 0 < N → w283547 N (u N) = w283547 N γ.1 := fun N o => un e o (a N o) ((q N o).symm ▸ t.v040221 N)
    exact ⟨γ, ((lv D 3).1 γ).2 ⟨p, w138662.2 ((k 3 three_pos).symm.trans (w138662.1 c))⟩, h.v089970 w079641 t (e.v509008 w079641).1,
      fun N o => w138662.2 (k N o)⟩
  · rintro ⟨γ, p, rfl, q⟩
    obtain ⟨p, c⟩ := ((lv D 3).1 γ).1 p
    obtain ⟨β, t⟩ := h.w217802 w079641 l1 p
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact ⟨w138662.2 ((w138662.1 (q 3 three_pos)).trans (w138662.1 c)), τ, _, fun _ => β.1, (w195029 w079641 c0 w969539 m).2 ⟨β, rfl, fun _ _ => rfl⟩,
      rfl, (h.v089970 w079641 t m).symm, fun N o => (w138662.1 (q N o)).symm ▸ t.v040221 N⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨w', e', q⟩ := e.v308409 w079641 c0 w120277
    obtain ⟨u', a'⟩ := e'.w564908 w079641 c0 w120277 h.tov574918
    have k : ∀ N, 0 < N → w283547 N (u' N) * w283547 N (u N) = 1 := fun N o =>
      w534253.v584265 (h.w271788 o) (mul_one 1) (q N o ▸ (a' N o).mul (a N o)) .v122109
    refine ⟨u', ⟨w138662.2 ?_, _, _, w', e', rfl, rfl, a'⟩, fun N o => w138662.2 (by rw [map_mul, k N o, map_one])⟩
    rw [map_one, ← k 3 three_pos, w138662.1 c, map_one, mul_one]
  · rintro σ σ' _ _ _ u u' ⟨c, τ, τ', w, e, rfl, rfl, a⟩ ⟨c', x, τ'', w', e', q, rfl, a'⟩
    obtain rfl := h.bij.2.1 (e.v509008 w079641).2 (e'.v509008 w079641).1 q
    exact ⟨w138662.2 (by rw [map_mul, w138662.1 c, w138662.1 c', map_one, mul_one]), _, _, _, e.mul w079641 c0 w969539 w120277 e', rfl, rfl,
      fun N o => by rw [map_mul, map_mul]; exact (a' N o).mul (a N o)⟩
  · rintro M σ _ _ u o d ⟨c, τ, τ', w, e, rfl, rfl, a⟩ _ m₀
    obtain ⟨x, m, rfl⟩ := h.bij.2.2 m₀
    obtain ⟨x', w', e', q⟩ := e.v764731 w120277 o m
    obtain ⟨u', a'⟩ := e'.w564908 w079641 c0 w120277 h.tov574918
    have k := w138662.2 (un e o (q ▸ a' M o) (a M o))
    refine ⟨_, u', ⟨w138662.2 ?_, _, _, w', e', rfl, rfl, a'⟩, k⟩
    rw [co e' a' 3 M o d, ← w138662.1 c, co e a 3 M o d]
    exact w138662.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (k i j)
  · have e := w842049.v376620 w079641 m
    obtain ⟨u, a⟩ := e.w564908 w079641 c0 w120277 h.tov574918
    exact ⟨u, ⟨w138662.2 (un e three_pos (a 3 three_pos) (by rw [w343131.1 c, map_one, map_one]; exact .v122109)), _, _, v, e, rfl, rfl, a⟩,
      fun N o => w001139.1 (a N o)⟩

end w581521.w234091.w236753
