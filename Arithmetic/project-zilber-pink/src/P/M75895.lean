import P.M30728
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

theorem w671812 {M : w427199 n A} (h : w954675 H.L (A.subtype.mapMatrix M)) : w954675 H.L M := fun y => Matrix.ext fun a b => Subtype.ext (by
  have := w536605 (h fun i => (y i : R)) a b
  simpa [Matrix.mul_apply, w581521.ad, Matrix.sum_apply, mulVec, dotProduct] using this)
theorem w935453 (γ : w161820 H R) (γ' : w161820 H A) (h : g ∈ w938593 H Λ ⊤ ν) (e : ∀ a b, g a b ∈ A) : g ∈ w938593 H Λ A ν := by
  obtain ⟨M, rfl⟩ : ∃ M : w427199 n A, g = A.subtype.mapMatrix M := ⟨of fun a b => ⟨g a b, e a b⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (w340474 γ).1 h
  refine (w439268 A γ'.two _).le ⟨M, (w340474 γ').2 ⟨w671812 h1, fun a b f => Subtype.ext ?_⟩, rfl⟩
  have := h2 a b f
  rwa [← map_one A.subtype.mapMatrix, ← map_sub] at this
theorem w336119 (γ : w161820 H R) (h : g ∈ w938593 H Λ ⊤ ν) (a) : g a a = 1 := by
  simpa [w071842] using w536605 (w696268 γ h (H.wt a)) a a
theorem w138027 (h : ∀ a b, g a b ∈ A) (h' : ∀ a b, g' a b ∈ A) (a b) : (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem w112899.w883604 (γ' : w112899 H A) {u t : w427199 n R} (hu : u ∈ w938593 H Λ ⊤ ν) (ht : t ∈ T H ⊤) (e : ∀ a b, (u * t) a b ∈ A) :
    u ∈ w938593 H Λ A ν ∧ t ∈ T H A := by
  have γ := γ'.map A.subtype
  obtain ⟨v, -, rfl⟩ := w468405.1 ht
  have h1 : w150603 H v ∈ T H A := γ.tor (w713257 v) (w798973 v) (w361759 (Set.mem_singleton _) _) fun i => by
    simpa [w150603, w336119 γ.tow161820 hu] using e i i
  obtain ⟨t', t1, t2⟩ := w296321 h1
  refine ⟨w935453 γ.tow161820 γ'.tow161820 hu fun a b => ?_, h1⟩
  rw [← mul_one u, ← t2, ← mul_assoc]
  exact w138027 e (w740360 γ'.two (w202949 (Λ := Λ) t1)) a b
theorem w684264 {z : A} (h : IsUnit z) : ∃ r ∈ A, (z : R) * r = 1 :=
  let ⟨r, hr⟩ := h.exists_right_inv; ⟨r, r.2, by simpa using congrArg Subtype.val hr⟩
section
variable {K : Type} [Field K] {O : ValuationSubring K} (γ' : w112899 H O.toSubring) {g : w427199 n K}
include γ'
theorem w112899.v388146 (hi : H.wt i ≠ 0) (w456038 : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) (a : Kˣ) (ha : a.1 ∉ O) :
    ∃ m ρ b, w129986 H i j m ρ ∧ ∃ k ∈ G H Λ O.toSubring, x H i a.1 = x H j b * H.w857491 ρ a * k := by
  have γ := γ'.map O.toSubring.subtype
  have w465623 : a⁻¹.1 ∈ O.toSubring := by rw [Units.val_inv_eq_inv_val]; exact (O.mem_or_inv_mem a.1).resolve_left ha
  have hj := w885192 e hi
  obtain ⟨m, ν, c, hm⟩ := γ'.w255345 i j hi e
  obtain ⟨r, r1, r2⟩ := w684264 hm
  rw [SubringClass.coe_intCast] at r2
  obtain ⟨b, w747348, w583709⟩ : ∃ b ∈ O.toSubring, 2 * a.1 = 2 + m * a.1 * b := ⟨2 * (1 - a⁻¹.1) * r,
    mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem (one_mem _) w465623)) r1, by
      linear_combination (-2 * a.1 * (1 - a⁻¹.1)) * r2 + 2 * a.mul_inv⟩
  have := c.v122109 γ.tow161820 (IsUnit.of_mul_eq_one r r2) a.1 b a w583709
  rw [a.mul_inv] at this
  refine ⟨m, ν, b * a⁻¹.1, c, _, mul_mem (w808477 hi w456038 (one_mem _)) (w808477 hj (w532924 e w456038) (neg_mem w747348)), ?_⟩
  rw [← mul_assoc, ← this, mul_assoc, w528672 γ.tow161820 hj, mul_one]
theorem w112899.w451289 (hμ : w682062 H Λ μ) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ w938593 H Λ ⊤ μ, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * t * k := by
  have γ := γ'.map O.toSubring.subtype
  have := v738330 γ.tow161820 γ.w739279 (Z := {z | ∃ t, ∃ k ∈ G H Λ O.toSubring, z = w150603 H t * k}) ?_ hμ
    ⟨1, 1, one_mem _, by rw [w241829, one_mul]⟩ (by rintro t _ ⟨s, k, b, rfl⟩; exact ⟨t * s, k, b, by rw [← mul_assoc, w119666]⟩) hg
  · obtain ⟨u, a, _, ⟨t, k, b, rfl⟩, e⟩ := this
    exact ⟨u, a, _, w954821 t, k, b, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi w456038 e a _ ⟨t, k, hk, rfl⟩
  rw [← mul_assoc, w590619]
  generalize (v157470 t (H.wt i))⁻¹.1 * a = a
  by_cases ha : a ∈ O
  · exact ⟨0, _, ⟨t, _, mul_mem (w808477 hi w456038 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by rw [v757584, one_mul, mul_assoc]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
  obtain ⟨m, ρ, b, -, k', w475049, f⟩ := γ'.v388146 hi w456038 e a ha
  refine ⟨v157470 t (H.wt j) * b, _, ⟨t * fun s => a ^ ρ s, _, mul_mem w475049 hk, rfl⟩, ?_⟩
  rw [← w119666, mul_assoc (w150603 H t) (w150603 H _), ← mul_assoc (x H j _), ← w971572, f, w495937]
  simp only [mul_assoc]
theorem w112899.int (hg : g ∈ G H Λ ⊤) (h : ∀ a b, g a b ∈ O) : g ∈ G H Λ O.toSubring := by
  obtain ⟨u, a, t, b, k, d, rfl⟩ := γ'.w451289 (w546576 γ'.w739279) hg
  obtain ⟨k', w456038, w475049⟩ := w086024 (γ'.map O.toSubring.subtype).tow161820 d
  obtain ⟨p, q⟩ := γ'.w883604 a b fun s r => by
    rw [← mul_one (u * t), ← w475049, ← mul_assoc]
    exact w138027 h (w740360 γ'.two w456038) s r
  exact mul_mem (mul_mem (w828747 p) (w202949 q)) d
end

theorem w729597 : w776871 := fun n l H σ => by
  obtain ⟨c, hc⟩ := w321958 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.v791575
  exact ⟨γ'.int hg, γ'.w451289 (w546576 σ) hg⟩

end w581521.w476069.v011509
