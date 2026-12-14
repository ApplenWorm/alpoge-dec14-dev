import P.M37746
import P.M88712
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
variable {ν ν' w838454 μ ρ : Fin l → ℤ} {Λ Λ' : v574918 l} {g g' : w427199 n R}

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem w785547 (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H ⊤ Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  (w185369 fun i a b c _ => Submonoid.mem_comap.2 (w124579 φ h2 i c ▸ w676317 a b trivial) : _ ≤ (U H ⊤ Ψ).comap φ.mapMatrix) h
theorem w517156 (h : g ∈ T H ⊤) : φ.mapMatrix g ∈ T H ⊤ :=
  (w935568 fun ν u _ _ => Submonoid.mem_comap.2 (w956639 φ ν u ▸ w553200 ν trivial trivial) : _ ≤ (T H ⊤).comap φ.mapMatrix) h
theorem w945853 (h2 : IsUnit (2 : R)) (s) (a : w295602 n R) : φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => w124579 _ h2 i _)
theorem w753623.w089874 (γ : w753623 H R) {M : Submonoid (w427199 n R)} (hx : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ρ → ∀ a, φ a = 0 → x H i a ∈ M)
    (hg : g ∈ w938593 H Λ ⊤ ρ) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  classical
  have nd := (Finset.univ.filter fun i => H.wt i ∈ v836415 Λ ρ 0).nodup_toList
  have hs : ∀ i, i ∈ (Finset.univ.filter fun i => H.wt i ∈ v836415 Λ ρ 0).toList ↔ H.wt i ∈ v836415 Λ ρ 0 := by simp
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.v233583 (v011509.v674825 Λ) nd hs (γ.w171840.1 hg)
  have := ((γ.map φ).v233583 (v011509.v674825 Λ) nd hs (one_mem _)).unique (y₁ := fun i => φ (a i)) (y₂ := 0)
    ⟨fun i b => by simp [a1 i b], h1.symm.trans (w945853 φ γ.two _ a)⟩ ⟨fun _ _ => rfl, by simp [F, v757584]⟩
  exact v011509.w255173 fun i b => hx i ((hs i).1 b).1 ((hs i).1 b).2 _ (congrFun this i)
end
theorem w161820.v220620 (γ : w161820 H R) (hg : g ∈ w938593 H Λ ⊤ ρ) (h : g ∈ w681938 H R (w915899 (-ρ))) : g = 1 :=
  sub_eq_zero.1 (w842307 (γ.w171840.1 hg).2 (sub_mem h (w310763 (zero_mem (w915899 (-ρ))) _)) fun v a b => by
    have : 0 ≤ v ⬝ᵥ -ρ := b
    have := a.2
    rw [dotProduct_neg] at *; omega)
theorem w161820.w257265 (γ : w161820 H R) {u t v : w427199 n R} (hu : u ∈ w938593 H Λ ⊤ (-ρ)) (ht : t ∈ T H ⊤) (w573381 : v ∈ w938593 H Λ ⊤ ρ) (e : u * t * v = 1) :
    u = 1 ∧ t = 1 ∧ v = 1 := by
  obtain ⟨v', v1, v2, -⟩ := γ.w340419 w573381
  have e1 : u * t = v' := by rw [← mul_one (u * t), ← v2, ← mul_assoc, e, one_mul]
  obtain rfl := γ.v220620 v1 (e1 ▸ w680974 (γ.w140362 hu) (w424003 (w915899 (-ρ)) ht).2 fun _ a _ b => add_mem a b)
  obtain ⟨t', t1, t2, -⟩ := w296321 ht
  obtain rfl := γ.v220620 hu (left_inv_eq_right_inv e1 t2 ▸ (w424003 _ t1).2)
  exact ⟨rfl, by rwa [one_mul] at e1, by rwa [mul_one] at v2⟩
variable (H Λ) in
def w773707 (ν ν' : Fin l → ℤ) : Prop := ∃ ω ∈ w104045 H Λ, ∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν
theorem w773707.symm (h : w773707 H Λ ν ν') : w773707 H Λ ν' ν :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := w685937 a; ⟨ω, c, fun v => (b _).symm.trans (congrArg (· ⬝ᵥ ν') (LinearMap.congr_fun d v))⟩
theorem w773707.trans (h : w773707 H Λ ν ν') (h' : w773707 H Λ ν' w838454) : w773707 H Λ ν w838454 :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem c a, fun v => (d _).trans (b v)⟩
theorem w555204 (h : Λ ≤ Λ') : w104045 H Λ ≤ w104045 H Λ' := Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, h s, e⟩
theorem w313671 (ω : w707904 l) (ν) : ∃ ν', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ ν' := ⟨fun k => ω (Pi.single k 1) ⬝ᵥ ν, fun v => by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]⟩
theorem Std.v202846 (σ : Std H) (Λ ρ ν) : ∃ ν', w773707 H Λ ν' ν ∧ ∀ v, v010796 H ρ Λ v → 0 ≤ v ⬝ᵥ ν' :=
  let ⟨ω, a, b⟩ := σ.w351015 Λ ρ ν; let ⟨ν', c⟩ := w313671 ω ν; ⟨ν', ⟨ω, a, c⟩, fun v p => c v ▸ b v p⟩
theorem Std.w793683 (σ : Std H) (h : w773707 H Λ ν ν') {p : ℤ → Prop} (e : ∀ i, p (H.wt i ⬝ᵥ ν')) (i) : p (H.wt i ⬝ᵥ ν) := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨j, f⟩ := (σ.w026641 a).1 _ ⟨i, rfl⟩
  rw [← b, ← f]; exact e j
theorem Std.w492761 (σ : Std H) {μ μ'} (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (m' : ∀ i, H.wt i ⬝ᵥ μ' ≤ 1) (h : w773707 H Λ (ν - μ) (ν - μ')) :
    w773707 H (w095070 Λ ν) μ μ' := by
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  have k : ∀ {μ}, (∀ i, H.wt i ⬝ᵥ μ ≤ 1) → ∃ η, w773707 H (w095070 Λ ν) η μ ∧ w773707 H Λ (ν - η) (ν - μ) ∧ ∀ v, v010796 H ρ Λ v → 0 ≤ v ⬝ᵥ (ν - η) := fun {μ} m => by
    obtain ⟨ω, a, b⟩ := σ.w351015 (w095070 Λ ν) ρ (-μ)
    obtain ⟨η, c⟩ := w313671 ω μ
    refine ⟨η, ⟨ω, a, c⟩, ⟨ω, w555204 inf_le_left a, fun v => ?_⟩, ?_⟩
    · rw [dotProduct_sub, dotProduct_sub, c, sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v011509.w844146.1 ((σ.w026641 a).2 v)).2)]
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    have := fun z => b _ ⟨⟨i, rfl⟩, v011509.w844146.2 ⟨p, z⟩, q⟩
    have := r2 i q
    have := σ.w793683 (p := (· ≤ 1)) ⟨ω, a, c⟩ m i
    simp only [dotProduct_neg, dotProduct_sub, c] at *
    omega
  obtain ⟨η, a1, a2, a3⟩ := k m
  obtain ⟨η', w747348, w583709, w462446⟩ := k m'
  obtain ⟨ω, c, d⟩ := a2.trans (h.trans w583709.symm)
  obtain rfl := sub_right_injective (σ.w424817 (fun a b _ => r1 a b) a3 w462446 c d)
  exact a1.symm.trans w747348
theorem w753623.w920689 {A : Subring R} (γ : w753623 H A) (h : w773707 H Λ ν ν') : ∃ s ∈ G H Λ A, ∀ u, s * H.w857491 ν u = H.w857491 ν' u * s := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨s, s1, w, s2, rfl⟩ := γ.w413819 a
  exact ⟨_, v011509.w498036 γ.two s1, (w026570 A.subtype s2).w857491 b⟩

variable (γ : w753623 H R) (δ : w112899 H R)
include γ δ
theorem w753623.v569334 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Submonoid (w427199 n R)}
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a, φ a = 0 → x H i a ∈ M) (ht : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ M)
    (hg : g ∈ G H Λ ⊤) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  obtain ⟨g', g1, g2, -⟩ := γ.w086024 hg
  obtain ⟨u, a, t, b, v, c, rfl⟩ := γ.v382616 δ φ (fun a b => v011509.w546576 (Λ := ⊤) γ.w739279 a b trivial) (γ.w484050 hg).1 g2 (γ.w484050 hg).2 (γ.w484050 g1).2 h1
  obtain ⟨e1, e2, w694113⟩ := (γ.map φ).w257265 (w785547 φ γ.two a) (w517156 φ b) (w785547 φ γ.two c) (by rwa [← map_mul, ← map_mul])
  exact mul_mem (mul_mem (γ.w089874 φ (fun i p q => hx i (v011509.w261365 q.ne') p) a e1) (ht t b e2))
    (γ.w089874 φ (fun i p q => hx i (v011509.w261365 q.ne') p) c w694113)
theorem w753623.w940786 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (sj : Function.Surjective φ) :
    w219913 H R' Λ ≤ (w219913 H R Λ).map φ.mapMatrix := by
  rintro g ⟨a, w, b, c⟩
  obtain ⟨s, s1, w', s2, w624511⟩ := γ.w413819 c
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun w624511)
  obtain ⟨t, ht, rfl⟩ := (δ.map φ).v687809 ((γ.map φ).map (Subring.topEquiv (R := R')).symm.toRingHom).two a (w558780 φ γ.two s1) b (w026570 φ s2)
  exact mul_mem ⟨s, ⟨s1, _, s2, c⟩, rfl⟩ (Submonoid.monotone_map w953656 (w194135 φ sj ht))
theorem w753623.w716071 [IsLocalRing R] (hμ : w682062 H Λ μ) (hν : w682062 H Λ ν) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ w938593 H Λ ⊤ μ, ∃ s ∈ w219913 H R Λ, ∃ y ∈ G H Λ ⊤,
    ∃ v ∈ w938593 H Λ ⊤ ν, (IsLocalRing.residue R).mapMatrix y = 1 ∧ g = u * s * y * v := by
  have sj := IsLocalRing.residue_surjective (R := R)
  obtain ⟨u, u1, s, s1, v, v1, e⟩ := (γ.map (IsLocalRing.residue R)).w530282 hμ hν (w558780 (IsLocalRing.residue R) γ.two hg)
  replace u1 := w752541 _ γ.two sj u1
  replace v1 := w752541 _ γ.two sj v1
  replace s1 := γ.w940786 δ _ sj s1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨s, s1, rfl⟩ := s1
  obtain ⟨t, t1, t2, w823203⟩ := γ.w086024 (mul_mem (w828747 u1) s1.1)
  obtain ⟨v', v2, v3, w490815⟩ := γ.w086024 (w828747 v1)
  refine ⟨u, u1, s, s1, _, mul_mem (mul_mem t1 hg) v2, v, v1, ?_, by rw [mul_assoc, mul_assoc _ v', w490815, mul_one, ← mul_assoc, t2, one_mul]⟩
  rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [← mul_assoc, w823203, one_mul, v3, map_one]

end w581521.w476069
