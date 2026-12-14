import P.M39760
import P.M81274

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w167404
open Matrix w581521.L w260135
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Subring ℚ}
theorem w854956 (x : Matrix ι ι ℚ) : w342685 ℚ x = x := by ext; simp
theorem w562026 {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : w015127 B.toSubmodule b b')
    (m : ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ Fintype.card ι ^ 2 * (Fintype.card ι).factorial → (a : ℚ)⁻¹ ∈ Γ) :
    ∃ z ∈ Γ.matrix, z ∈ B ∧ (∀ a ∈ B, a * z = z * a) ∧ z * ∑ j, b j * b' j = 1 := by
  obtain ⟨z, w617143, w020316, w209388⟩ := d.w174531
  have c : ∀ w, (∑ j, b j * b' j) * w = 0 → w = 0 := fun w e => by rw [← one_mul w, ← w209388, mul_assoc, e, mul_zero]
  obtain ⟨w, w247127, -, w850106⟩ := w891789 (x := ∑ j, b j * b' j) (c := 1 * (Fintype.card ι).factorial) (fun t v n e => by
    rcases (d.w910061 (K := ℂ)).v930430 t with ⟨s, -, f⟩ | ⟨a, c, a1, c1, f⟩
    · refine (n ?_).elim
      simp only [← map_mul, ← map_sum] at f
      rw [← one_mulVec v, ← f, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← e]
      exact (congrArg _ (sub_self _)).trans (mulVec_zero _)
    · exact w445323 ⟨a, a1.2, by rw [f]; simp⟩ c1.1 c1.2) (by positivity) (fun w => c _) Γ
    (sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  obtain rfl : w = z := by
    rw [← mul_one w, ← mul_eq_one_comm.1 w209388, ← mul_assoc, ← sub_eq_zero.1 (c _ w850106), one_mul]
  exact ⟨w, w247127, w617143, w020316, w209388⟩

end
theorem w628044 (h : w161820 y U ρ τ i m M) (n : ¬l ∣ m) {x : w295602 D.n ℚ_[l]} (a : x ∈ w650785 U ℚ_[l]) (b : ∀ j, x j ∈ PadicInt.subring l) :
    w541791 ρ _ x ∈ w635444 l := by
  have := w237795 (Subring.mem_comap.1 (w368934 n)) (h.int l _ (.inr ⟨x, ⟨a, b⟩, rfl⟩))
  rwa [map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this
theorem v515891 (c : w773707 y U ρ i) {b} (m : b ∈ w413114 U ρ i) : w342685 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * w342685 _ b * (c.V l)⁻¹.1 := by
  rw [c.vb l b m, Units.mul_inv_cancel_right]
theorem w944199 (c : w773707 y U ρ i) {x} (m : x ∈ U) : ∃ z ∈ w650785 U ℚ_[l], ((∀ j, x j ∈ w447730 l) → ∀ j, z j ∈ PadicInt.subring l) ∧
    w342685 ℚ_[l] (c.ρ' x) = (c.V l).1 * w541791 ρ _ z * (c.V l)⁻¹.1 := by
  have a := (c.w944199 l _ (Submodule.subset_span ⟨x, m, rfl⟩)).1.2
  refine ⟨_, a, fun h => w430380 (c.int l).2.2 h, ?_⟩
  rw [(c.w944199 l _ a).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
  exact (w356792 _ _ x).symm
theorem w067924 (c : w773707 y U ρ i) {b} (m : b ∈ w413114 U ρ i) {x} (p : x ∈ U) :
    c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := w897329 (K := ℚ_[2]) (by
  obtain ⟨z, a, -, e⟩ := w944199 (l := 2) c p
  have : w342685 ℚ_[2] b * w541791 ρ _ z = w541791 ρ _ z * w342685 ℚ_[2] b := LinearMap.eqOn_span
    (f := LinearMap.mulLeft _ (w342685 ℚ_[2] b) ∘ₗ w541791 ρ _) (g := LinearMap.mulRight _ (w342685 ℚ_[2] b) ∘ₗ w541791 ρ _)
    (Set.forall_mem_image.2 fun x p => show w342685 ℚ_[2] b * w541791 ρ _ _ = w541791 ρ _ _ * w342685 ℚ_[2] b by
      rw [w356792]
      exact (map_mul (w342685 ℚ_[2]) _ _).symm.trans ((congrArg _ (m _ (.inr ⟨x, p, rfl⟩)).symm).trans (map_mul _ _ _))) a
  rw [map_mul, map_mul _ (c.ρ' x), v515891 c m, e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (w342685 _ b), this, mul_assoc])
theorem w460362 (l1 : w810138.v804937) (w575353 : w443054) (h : Real D U ρ y τ) {Γ : Subring ℚ} (m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix) :
    w765278 y U Γ ρ :=
  ⟨fun x e => (h.2.2.2.1 x e).2, ⟨_, ((l1 g).1 τ h.2.1).2.2.1, fun x e => (w575353 D g U ρ y τ h x e).1⟩, m⟩

theorem v708981 (l1 : w810138.v804937) (w575353 : w443054) (h : w161820 y U ρ τ i m M) (n : ¬l ∣ m) (c : w773707 y U ρ i) : w765278 y U (w447730 l) c.ρ' :=
  w460362 l1 w575353 c.re fun x e o => by
    obtain ⟨z, a, b, f⟩ := w944199 (l := l) c e
    show w342685 ℚ_[l] _ ∈ w635444 l
    rw [f]; exact mul_mem (mul_mem (c.int l).1.1 (w628044 h n a (b o))) (c.int l).1.2
theorem w228715 (l1 : w810138.v804937) (w575353 : w443054) (h : w161820 y U ρ τ i m M) (n : ¬l ∣ m) : w765278 y U (w447730 l) ρ := w460362 l1 w575353 h.un.re fun x e o =>
  (congrArg (· ∈ w635444 l) (w356792 ρ _ x)).mp (w628044 h n (Submodule.subset_span ⟨x, e, rfl⟩) o)
theorem w007793 (c : w773707 y U ρ i) {b} (e : b ∈ w413114 U ρ i) (o : b ∈ (w447730 l).matrix) : c.γ.1 * b * c.γ⁻¹.1 ∈ (w447730 l).matrix := by
  show w342685 ℚ_[l] _ ∈ w635444 l
  rw [v515891 c e]; exact mul_mem (mul_mem (c.int l).1.1 o) (c.int l).1.2

theorem v424036 (a2 : w810138.F.w410957) (l1 : w810138.v804937) (w924829 : F.w311857) (w485162 : F.w814132) (w575353 : w443054) (r1 : w590087) : v508713 := fun D g => by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨w591178 D.n (Fintype.card (w613553 g × w613553 g)) + Fintype.card (w613553 g) ^ 2 * (Fintype.card (w613553 g)).factorial + 2 +
    ∑ p : Fin D.n × Fin D.n, ((w825663 D.L ℚ)⁻¹ p.1 p.2).den, fun y U ρ τ i m M N h w807418 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ w447730 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    w368934 fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @w755921 (w613553 g) _ _ D y U (w447730 l) (fun c => w240050.w769822.w223935 a2) w924829 w485162 h.un.re.1 N w807418 (w368934 fun d => n (d.mul_left _))
    (w459611 _ fun a e => u a (le_add_left e)) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (w228715 l1 w575353 h nm) (w228715 l1 w575353 h nm)
  obtain ⟨π, q⟩ := hf (v708981 l1 w575353 h nm c₁) (v708981 l1 w575353 h nm c₂)
  obtain ⟨b, b', d, bi⟩ := v761929 (Γ := w447730 l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).w523663 p
  obtain ⟨w, w247127, w187560, w850106, w392929⟩ := w562026 d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨w087246, w105579, w358612⟩ := q T
  obtain ⟨f1, f2, w207706⟩ := v463997 d w187560 w850106 w392929 c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => w207706 _ _ (w105579 x e) (fun a o => w067924 c₁ o e) fun a o => w067924 c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (w358612 ψ k.1)⟩, ?_⟩
  have t : T ∈ (w447730 l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (w447730 l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (w447730 l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (w007793 c₂ (d.m' j).1 (bi j).1) (w087246 t))
      (w007793 c₁ (Subalgebra.mul_mem _ (d.m' j).2 w187560) (Subring.mul_mem _ (bi j).2 w247127))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this

end w581521.w418758.w167404
