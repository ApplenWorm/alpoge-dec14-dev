import P.M75895
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

open IsLocalRing
variable (H Λ R) in
def w213321 : Prop := ∀ ν, ∀ g ∈ G H Λ (⊤ : Subring R), IsUnit (lead H ν g) →
  ∃ u ∈ w938593 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ w938593 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (w095070 Λ ν) (⊤ : Subring R), g = u * m * u'
theorem w035940 {c : ℕ} (h : IsUnit (c.factorial : R)) : v364617 c (⊤ : Subring R) := let ⟨b, hb⟩ := h.exists_left_inv; ⟨b, trivial, hb⟩
theorem w414567 {c c' : ℕ} (h : c ≤ c') (u : IsUnit (c'.factorial : R)) : IsUnit (c.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem w948242 (w641148 : w710439) (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → w112899 H R ∧ ∀ Λ, w213321 H R Λ := by
  obtain ⟨c1, h1⟩ := w321958 σ
  obtain ⟨c2, -, h2⟩ := w641148 n l H σ
  refine ⟨c1 + c2, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (w035940 (w414567 (by omega) u)) ν g ⟨?_, w165530 γ.tow161820 hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := w086024 γ.tow161820 hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
theorem w952275 [IsLocalRing R] (e : g * g' = 1) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ¬IsUnit (g a b)) : IsUnit (lead H ν g) := by
  have d := twoBlockTriangular_det ((residue R).mapMatrix g) (fun a => 0 ≤ H.wt a ⬝ᵥ ν) fun a p b q =>
    (residue_eq_zero_iff _).2 (h a b (by
      have p' : ¬0 ≤ H.wt a ⬝ᵥ ν := p
      have q' : 0 ≤ H.wt b ⬝ᵥ ν := q
      rw [sub_dotProduct]; omega))
  have u : IsUnit ((residue R).mapMatrix g).det := by rw [← RingHom.map_det]; exact (isUnit_det_of_right_inverse e).map _
  rw [d] at u
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  rw [lead, RingHom.map_det]
  exact (isUnit_of_mul_isUnit_left u).ne_zero
theorem w242484 (γ : w161820 H R) (h : g ∈ w938593 H Λ ⊤ ν) {a b} (e : a ≠ b) (f : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0) : g a b = 0 := by
  have := ((w340474 γ).1 h).2 a b fun z => f.not_gt z.2
  rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
theorem w087733 (h : g ∈ w938593 H Λ A ν) : g ∈ w938593 H Λ ⊤ ν :=
  w378753 (P := (· ∈ w938593 H Λ ⊤ ν)) (one_mem _) (fun _ _ b _ _ => w747137 b.1 b.2 trivial) (fun _ _ => mul_mem) h
theorem w844146 {v} : v ∈ w095070 Λ ν ↔ v ∈ Λ ∧ v ⬝ᵥ ν = 0 := Iff.rfl
theorem w486795 (r : w682062 H Λ ν) (h : g ∈ G H (w095070 Λ ν) A) : g ∈ T H A :=
  w838960 (Λ := w095070 Λ ν) (P := (· ∈ T H A)) (fun u a => w468405.2 ⟨u, a, rfl⟩)
    (fun i a b _ _ => (r i a (w844146.1 b).1 (w844146.1 b).2).elim) (fun _ _ => mul_mem) h
theorem w112899.w337680 [IsLocalRing R] (γ : w112899 H R) (w641148 : w213321 H R Λ) (hμ : w682062 H Λ μ) (hν : w682062 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ w938593 H Λ ⊤ μ, ∃ s ∈ w247045 H Λ ⊤, ∃ v ∈ w938593 H Λ ⊤ (-ν), ∃ t ∈ T H ⊤, ∃ v' ∈ w938593 H Λ ⊤ ν, g = u * s * (v * t * v') := by
  obtain ⟨u, a, s, b, y, ⟨w223984, y2⟩, rfl⟩ := γ.w513709 hμ hν (J := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ w938593 H Λ ⊤ ν})
    ⟨one_mem _, by rw [map_one]; exact one_mem _⟩ (fun i a p q r y hy => ⟨mul_mem (w808477 p q trivial) hy.1, by
      rw [map_mul, w124579 _ γ.two]
      refine r.elim (fun r => mul_mem (w747137 q r trivial) hy.2) fun r => ?_
      rw [(residue_eq_zero_iff _).2 r, v757584, one_mul]; exact hy.2⟩) hg
  obtain ⟨y', -, e⟩ := w086024 γ.tow161820 w223984
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := w641148 ν y w223984 (w952275 e fun a b f => (residue_eq_zero_iff _).1
    (w242484 (γ.map (residue R)).tow161820 y2 (fun z => by simp [z] at f) f.le))
  exact ⟨u, a, s, b, v, v1, t, w486795 hν t1, v', v2, rfl⟩
section
variable (h2 : IsUnit (2 : A)) {M : w427199 n A}
include h2
theorem w459426 (h : M ∈ w938593 H Λ ⊤ ν) : A.subtype.mapMatrix M ∈ w938593 H Λ A ν := (w439268 A h2 _).le ⟨M, h, rfl⟩
theorem w498036 (h : M ∈ G H Λ ⊤) : A.subtype.mapMatrix M ∈ G H Λ A := (w412881 A h2 _).le ⟨M, h, rfl⟩
theorem w972351 (h : M ∈ w247045 H Λ ⊤) : A.subtype.mapMatrix M ∈ w247045 H Λ A :=
  let ⟨a, w, b, c⟩ := h; ⟨w498036 h2 a, w, fun s t f => congrArg Subtype.val (b s t f), c⟩
theorem w036939 (h : g ∈ G H Λ A) : ∃ M ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix M :=
  let ⟨M, a, b⟩ := (w412881 A h2 Λ).ge h; ⟨M, a, b.symm⟩
end
section
variable [IsLocalRing A] (γ : w112899 H A) (w641148 : w213321 H A Λ)
include γ w641148
theorem w112899.w001357 (hμ : w682062 H Λ μ) (hν : w682062 H Λ ν) (hg : g ∈ G H Λ A) :
    ∃ u ∈ w938593 H Λ A μ, ∃ s ∈ w247045 H Λ A, ∃ v ∈ w938593 H Λ A (-ν), ∃ t ∈ T H A, ∃ v' ∈ w938593 H Λ A ν, g = u * s * (v * t * v') := by
  obtain ⟨M, a, rfl⟩ := w036939 γ.two hg
  obtain ⟨u, a1, s, a2, v, a3, t, w560602, v', w531508, rfl⟩ := γ.w337680 w641148 hμ hν a
  exact ⟨_, w459426 γ.two a1, _, w972351 γ.two a2, _, w459426 γ.two a3, A.subtype.mapMatrix t, (w286868 A).le ⟨t, w560602, rfl⟩, _,
    w459426 γ.two w531508, by simp only [map_mul]⟩
theorem w112899.v477196 (hg : g ∈ G H Λ A) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ∀ r ∈ A, g a b * r ≠ 1) :
    ∃ u ∈ w938593 H Λ A (-ν), ∃ m ∈ G H (w095070 Λ ν) A, ∃ u' ∈ w938593 H Λ A ν, g = u * m * u' := by
  obtain ⟨M, a, rfl⟩ := w036939 γ.two hg
  obtain ⟨M', -, e⟩ := w086024 γ.tow161820 a
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := w641148 ν M a (w952275 e fun a b f z => let ⟨r, r1, r2⟩ := w684264 z; h a b f r r1 r2)
  exact ⟨_, w459426 γ.two v1, _, w498036 γ.two t1, _, w459426 γ.two v2, by simp only [map_mul]⟩
end

variable {ϖ : Rˣ} {r : ℤ}
theorem w910959 (h : ϖ.1 ∈ A) (hr : 0 ≤ r) : (ϖ ^ r).1 ∈ A := by
  lift r to ℕ using hr; rw [_root_.zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h _
theorem w904076 (h : ϖ.1 ∈ A) (h' : ϖ⁻¹.1 ∉ A) : (ϖ ^ r).1 ∈ A ↔ 0 ≤ r := ⟨fun a => by_contra fun f => h' (by
  have := mul_mem a (w910959 h (r := -r - 1) (by omega))
  rwa [← Units.val_mul, ← _root_.zpow_add, show r + (-r - 1) = -1 by ring, _root_.zpow_neg_one] at this), w910959 h⟩
theorem w082909 (ν) (ϖ : Rˣ) : H.w857491 ν ϖ * H.w857491 (-ν) ϖ = 1 := by rw [w571527, add_neg_cancel]; simp [w555103.w857491]
theorem w821735 (ν) (ϖ : Rˣ) : H.w857491 ν ϖ ∈ T H (⊤ : Subring R) := w495937 (H := H) ν ϖ ▸ w954821 _
theorem v174850.w857491 {w : w189449 l} (h : v174850 H w g) (e : ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν) (ϖ : Rˣ) : g * H.w857491 ν ϖ = H.w857491 μ ϖ * g := Matrix.ext fun a b => by
  rw [w555103.w857491, w555103.w857491, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a = w (H.wt b)
  · rw [f, e, mul_comm]
  · rw [h a b f, zero_mul, mul_zero]
theorem w396951 (h : g ∈ G H Λ A) (k : ∀ v ∈ Λ, v ⬝ᵥ ν = 0) (ϖ : Rˣ) : g * H.w857491 ν ϖ = H.w857491 ν ϖ * g := Matrix.ext fun a b => by
  rw [w555103.w857491, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a - H.wt b ∈ Λ
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (k _ f)), mul_comm]
  · rw [w433694 h a b f, zero_mul, mul_zero]
theorem v757872 (w : w189449 l) (ν : Fin l → ℤ) : ∃ μ, ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν := by
  refine ⟨fun k => w.symm (Pi.single k 1) ⬝ᵥ ν, fun v => ?_⟩
  conv_rhs => rw [← w.symm_apply_apply v, pi_eq_sum_univ' (w v), map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
variable (H Λ A) in
def w007812 (a b : w427199 n R) : Prop := ∃ k ∈ G H Λ A, a = b * k
variable {a b c : w427199 n R}
theorem w007812.rfl : w007812 H Λ A a a := ⟨1, one_mem _, (mul_one _).symm⟩
theorem w007812.v712382 (h : a = b) : w007812 H Λ A a b := h ▸ .rfl
theorem w007812.trans (h : w007812 H Λ A a b) (h' : w007812 H Λ A b c) : w007812 H Λ A a c :=
  let ⟨_, p, q⟩ := h; let ⟨_, p', q'⟩ := h'; ⟨_, mul_mem p' p, by rw [q, q', mul_assoc]⟩
theorem w007812.symm (h : w007812 H Λ A a b) (γ : w161820 H R) : w007812 H Λ A b a :=
  let ⟨_, p, q⟩ := h; let ⟨k, p', q'⟩ := w086024 γ p; ⟨k, p', by rw [q, mul_assoc, q', mul_one]⟩
theorem w007812.mul (h : w007812 H Λ A a b) (c : w427199 n R) : w007812 H Λ A (c * a) (c * b) := let ⟨k, p, q⟩ := h; ⟨k, p, by rw [q, mul_assoc]⟩
theorem w927146 (h : ϖ.1 ∈ A) (hg : g ∈ U H A Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) :
    w007812 H Λ A (g * H.w857491 ν ϖ) (H.w857491 ν ϖ) := by
  obtain ⟨y, w223984, y2⟩ := w418142 (g := H.w857491 (-ν) ϖ) (G H Λ A) (fun i p q s t => ⟨_, w808477 p (k i p q).1 (mul_mem (w910959 h (by
    have := (k i p q).2; rw [dotProduct_neg]; omega)) t), w382173 _ _ i s⟩) hg
  exact ⟨y, w223984, by rw [← one_mul g, ← w082909 (H := H) ν ϖ, mul_assoc _ _ g, y2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (w082909 ν ϖ), mul_one]⟩
theorem w444931 (hg : g ∈ T H A) : w007812 H Λ A (g * H.w857491 ν ϖ) (H.w857491 ν ϖ) := ⟨g, w202949 hg, (w115973 hg).w857491 (fun _ => _root_.rfl) ϖ⟩
theorem w112899.w416230 (γ : w112899 H A) (c : w129986 H i j m ν) (hm : IsUnit (m : A)) : ∃ b ∈ A, v174850 H (w785338 _ ν c.two) (x H i 1 * x H j b * x H i 1) := by
  obtain ⟨p, hp, up⟩ := w755921 γ.tow161820 hm
  obtain ⟨r, r1, r2⟩ := w684264 up
  have w080042 : A.subtype p * r = 1 := r2
  exact ⟨-r, neg_mem r1, w349312 (γ.map A.subtype).tow161820 c (p := A.subtype p)
    (by simpa only [map_mul, map_ofNat, map_intCast] using congrArg A.subtype hp) (by linear_combination -w080042)⟩

end w581521.w476069.v011509
