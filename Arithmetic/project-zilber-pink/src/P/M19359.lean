import P.M09508

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (w467740 g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

def w409063 {G : ℕ} {ι : Type} (e : ι → w613553 G → ℤ) : Subgroup (w467740 G) where
  carrier := {γ | ∀ j, γ.1 *ᵥ e j = e j}
  one_mem' := fun _ => one_mulVec _
  mul_mem' := fun a b j => by rw [Submonoid.coe_mul, ← mulVec_mulVec, b j, a j]
  inv_mem' := fun {γ} a j => by
    conv_lhs => rw [← a j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
    exact one_mulVec _
def w517287 (H : v405338) (Γ : Subgroup (w467740 g)) (n : ℕ) : Subgroup (w467740 (g + (n + 1))) :=
  hat H Γ (n + 1) ⊓ w409063 fun j : Fin n => Pi.single (w694113 g (n + 1) (.inr (.inr j.succ))) 1
def w910061 (T : w300491 (g + (n + 1))) (y : Fin n → ℂ) : w167165 g n := (v918804 T, w443008 (v918804 T) fun i => w340883 T i 0, y)
def w026888 (γ : w467740 (g + (n + 1))) (p : w167165 g n) : w167165 g n := w910061 (v089970 γ.1 (v458770 p)) p.2.2
def v276023 (g n : ℕ) (t : ℂ) : w300491 (g + (n + 1)) := v394629 g (t • single 0 0 1)

theorem w203570 {R : Type} [CommRing R] (t : R) : (t • single 0 0 1 : w599178 (n + 1) R).IsSymm :=
  IsSymm.smul (transpose_single _ _ _) t
theorem w332747 (y : Fin n → ℂ) (t : ℂ) : (w553964 y + t • single 0 0 1).IsSymm := (isSymm_diagonal _).add (w203570 t)
theorem w182570 (l : w613553 g → ℤ) : (w519884 (w321856 n l))ᵀ * J (Fin g) ℚ * w519884 (w321856 n l) = 0 := by
  rw [w519884, w556592 _ Int.cast_zero, Matrix.mul_assoc, w217337, w317136]
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
theorem w200560 (A : v460876 g ℤ) (l : w613553 g → ℤ) : toR (v886128 A) *ᵥ (fun i => (l i : ℝ)) = fun i => ((A *ᵥ l) i : ℝ) := by
  funext i; simp [toR, v886128, mulVec, dotProduct]
theorem w237770 (τ : w300491 g) (v w : w613553 g → ℝ) : w443008 τ v + w443008 τ w = w443008 τ (v + w) := by
  rw [w443008, w443008, w443008, ← mulVec_add]; congr 1; funext i; simp
theorem w707713 {S : w300491 (n + 1)} : S ∈ w821985 ℂ (w087680 n) ↔ ∃ t : ℂ, t • single 0 0 1 = S := by
  have e : ∀ a : ℚ, (a • single 0 0 1 : w599178 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = (a : ℂ) • single 0 0 1 := fun a => by
    ext i j; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  refine ⟨fun h => Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ h), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    exact Submodule.mem_span_singleton.2 ⟨a, (e a).symm⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨_, Submodule.mem_span_singleton.2 ⟨1, rfl⟩,
      (e 1).trans (by rw [Rat.cast_one, one_smul])⟩)
theorem w006807 : ∀ S ∈ w087680 n, S.IsSymm := fun S h => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact w203570 a
theorem w683320 {μ : w599178 (n + 1) ℚ} {α : Fin n → ℕ} (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) (t : ℂ) : w532367 μ (w553964 y + t • single 0 0 1) = w221971 (μ 0 0 * t) * ∏ j, y j ^ α j := by
  have e : (μ.map (Rat.cast : ℚ → ℂ) * (w553964 y + t • single 0 0 1)).trace =
      μ 0 0 * t + ∑ j, α j / 2 * (log (y j) / (Real.pi * I)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, w553964, add_comm]
    simp [trace, Fin.sum_univ_succ, h, mul_comm]
  rw [w532367, e, w221971, w221971, mul_add, exp_add, Finset.mul_sum, exp_sum]
  congr 2
  funext j
  have p : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * I * (α j / 2 * (log (y j) / (Real.pi * I))) = α j * log (y j) by field_simp,
    exp_nat_mul, exp_log (hy j)]

variable (H : v405338) {γ δ : w467740 (g + (n + 1))} {p q : w167165 g n} {T : w300491 (g + (n + 1))}
theorem w784683 (h : γ ∈ w517287 H Γ n) : ∃ γ₀ ∈ Γ, ∃ (l : w613553 g → ℤ) (x : ℤ), w070497 γ γ₀ (w321856 n l) ((x : ℚ) • single 0 0 1) := by
  obtain ⟨⟨a, γ₀, h0, e⟩, f⟩ := h
  obtain ⟨γ₁, b, κ, d⟩ := H.v989340 a
  obtain rfl : γ₀ = γ₁ := Subtype.ext (e.trans (H.w603103 d))
  have z : ∀ x (j : Fin n), x ≠ .inr (.inr j.succ) → γ.1 (w694113 g _ x) (w694113 g _ (.inr (.inr j.succ))) = 0 := fun x j hx => by
    simpa [hx] using congrFun (f j) (w694113 g _ x)
  obtain ⟨l, rfl⟩ : ∃ l, b = w321856 n l := ⟨fun i => b i 0, Matrix.ext fun i j =>
    Fin.cases rfl (fun j => (d.hb i _).trans (z _ j nofun)) j⟩
  have k := d.v926915
  simp only [w182570, smul_zero, sub_zero] at k
  have w456038 : ∀ i (j : Fin n), κ i j.succ = 0 := fun i j => by rw [k, z (.inr (.inl i)) j nofun, Int.cast_zero]
  refine ⟨γ₀, h0, l, γ.1 (w694113 g _ (.inr (.inl 0))) (w694113 g _ (.inr (.inr 0))), ?_⟩
  convert d
  clear * - k w456038 d
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [k]
    · rw [d.w419095.apply, w456038]; simp [(Fin.succ_ne_zero i).symm]
  · rw [w456038]; simp [(Fin.succ_ne_zero j).symm]

theorem w976467 {γ₀ : w467740 g} (h : γ₀ ∈ Γ) (l : w613553 g → ℤ) : ∃ γ ∈ w517287 H Γ n, w070497 γ γ₀ (w321856 n l) (((0 : ℤ) : ℚ) • single 0 0 1) := by
  obtain ⟨γ, d⟩ := H.w758238 γ₀ (w321856 n l) (w203570 ((0 : ℤ) : ℚ)) fun i j => ⟨0, by simp [w182570]⟩
  refine ⟨γ, ⟨⟨d.w462907, γ₀, h, (H.w603103 d).symm⟩, fun j => funext fun x => Int.cast_injective (α := ℚ) ?_⟩, d⟩
  obtain ⟨x, rfl⟩ := (w694113 g _).surjective x
  rw [mulVec_single_one]
  refine (congrFun (congrFun d.eq _) _).trans ?_
  rw [v453658, w182570]
  rcases x with i | i | i <;> simp [w683382, w519884, w321856, Pi.single_apply, one_apply]

include H
theorem v026315 {γ₀ : w467740 g} {l : w613553 g → ℤ} {x : ℤ} (d : w070497 γ γ₀ (w321856 n l) ((x : ℚ) • single 0 0 1)) {τ : w300491 g}
    (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) {s : w300491 (n + 1)} (hs : s.IsSymm) : v089970 γ.1 (v749107 τ (w321856 n v) s) =
      v749107 (v089970 γ₀.1 τ) (w321856 n (toR (v886128 γ₀.1) *ᵥ v + fun i => (l i : ℝ)))
        (s + ((x - v407895 (fun i => l i) (toR (v886128 γ₀.1) *ᵥ v) : ℝ) : ℂ) • single 0 0 1) := by
  have e : w343542 (w519884 (w321856 n l)) = w321856 n fun i => (l i : ℝ) := by
    rw [w519884, w556592 _ Int.cast_zero, w343542, w556592 _ Rat.cast_zero]; simp
  rw [H.w672237 hτ _ hs d, v156606, e, w217337, ← w846704, w601501, Matrix.mul_assoc, Matrix.mul_assoc, w217337, w317136, w217337, w317136,
    ← v407895, ← v407895, w010805]
  clear * -
  congr 2
  ext i j
  simp only [v708981, w343542, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem w925851 {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) {s : w300491 (n + 1)} (hs : s.IsSymm) (y : Fin n → ℂ) :
    w910061 (v749107 τ (w321856 n v) s) y = (τ, w443008 τ v, y) := by rw [w910061, H.w405555 hτ _ hs, H.w760713 hτ _ hs]; rfl
theorem w692778 (h : T ∈ w982834 g (n + 1)) (t : ℂ) (y : Fin n → ℂ) : w910061 (T + v276023 g n t) y = w910061 T y := by
  rw [w910061, v276023, (H.w255345 h (w203570 t)).2.1, H.w384207 h (w203570 t), w910061]
theorem w192593 (h : T ∈ w982834 g (n + 1)) (t : ℂ) : T + v276023 g n t ∈ w982834 g (n + 1) := (H.w255345 h (w203570 t)).1
theorem w889794 (a : w419489 γ) (h : T ∈ w982834 g (n + 1)) (t : ℂ) : v089970 γ.1 (T + v276023 g n t) = v089970 γ.1 T + v276023 g n t :=
  ((H.w255345 h (w203570 t)).2.2.2 γ a).1
theorem w435194 (h : T ∈ w982834 g (n + 1)) (t u : ℂ) : T + v276023 g n t + v276023 g n u = T + v276023 g n (t + u) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  rw [v276023, v276023, v276023, ← H.w931863 hτ v hs, ← H.w931863 hτ v hs, ← H.w931863 hτ v (hs.add (w203570 t)), add_smul, add_assoc]
theorem w264106 {γ₀ : w467740 g} {l : w613553 g → ℤ} {x : ℤ} (d : w070497 γ γ₀ (w321856 n l) ((x : ℚ) • single 0 0 1)) {τ : w300491 g}
    (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) (y : Fin n → ℂ) : w026888 γ (τ, w443008 τ v, y) =
      (v089970 γ₀.1 τ, w443008 (v089970 γ₀.1 τ) (toR (v886128 γ₀.1) *ᵥ v + fun i => (l i : ℝ)), y) := by
  rw [w026888, w120287, v026315 H d hτ v (w332747 y _), w925851 H (w047994.w893910 H.w079641 γ₀ hτ) _ ((w332747 y _).add (w203570 _))]
theorem w707562 (w747348 : w971503) {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (j : Fin n) (x : w529675 g M) : co M (v749107 τ (w321856 n v) (w553964 y + t • single 0 0 1)) (some ⟨(j.succ, j.succ), le_rfl⟩, x) =
      co M (v749107 τ (w321856 n v) (w553964 y + t • single 0 0 1)) (none, x) * y j := by
  have m := H.v509008 hτ (w321856 n v) (w332747 y t)
  rw [w210605 w747348 m, w210605 w747348 m, H.w760713 hτ _ (w332747 y t), H.w335392 hτ _ (w332747 y t),
    w683320 (α := Pi.single j 1) (fun i => by simp [v665522, v821038, Pi.single_apply]) hy,
    w683320 (α := 0) (fun i => by simp [v665522, v821038]) hy,
    show (w321856 n v *ᵥ fun i => (v821038 (some ⟨(j.succ, j.succ), le_rfl⟩) i : ℝ)) = w321856 n v *ᵥ fun i => (v821038 none i : ℝ) by
      funext i; simp [mulVec, dotProduct, w321856, v821038, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]]
  simp [v665522, v821038, w221971, (Fin.succ_ne_zero j).symm, Pi.single_apply, pow_ite]

theorem w511466 (w743280 : w008834) (D : v974137 g (n + 1) M (w087680 n)) (h : T ∈ w982834 g (n + 1)) {T'} (h' : T' ∈ w982834 g (n + 1)) :
    w478944 (D.θ T) (D.θ T') ↔ ∃ δ ∈ w457624 g (n + 1) M, ∃ t, T' = v089970 δ.1 (T + v276023 g n t) := by
  refine (D.sep T h T' h').trans (exists_congr fun δ => and_congr_right fun _ => ?_)
  rw [(((w743280 g _).2.2 T h).2.2.2.2.2 _ w006807).2.2.2]
  exact ⟨fun ⟨_, ⟨_, a, b⟩, e⟩ => (w707713.1 a).imp fun t f => by rw [e, b, ← f, v276023],
    fun ⟨t, e⟩ => ⟨_, ⟨_, w707713.2 ⟨t, rfl⟩, rfl⟩, e⟩⟩

variable (w177911 : w752158)
include w177911
omit H in
theorem w054145 (h : p ∈ v003294 g n) : ∃ τ ∈ w499241 g, ∃ v y, (∀ j, y j ≠ 0) ∧ p = (τ, w443008 τ v, y) := by
  obtain ⟨v, e⟩ := ((w177911 g).1 _ h.1).1 p.2.1
  exact ⟨_, h.1, v, _, h.2, by rw [e]⟩
theorem w276972 (h : p ∈ v003294 g n) : v458770 p ∈ w982834 g (n + 1) ∧ w910061 (v458770 p) p.2.2 = p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := w054145 w177911 h
  rw [w120287]
  exact ⟨H.v509008 hτ _ (w332747 y _), w925851 H hτ v (w332747 y _) y⟩
theorem w718370 (a : γ ∈ w517287 H Γ n) (h : p ∈ v003294 g n) : w026888 γ p ∈ v003294 g n ∧ ∃ t, v458770 (w026888 γ p) = v089970 γ.1 (v458770 p + v276023 g n t) := by
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := w054145 w177911 h
  obtain ⟨γ₀, -, l, x, d⟩ := w784683 H a
  rw [w264106 H d hτ, w120287, w120287]
  refine ⟨⟨w047994.w893910 H.w079641 γ₀ hτ, hy⟩, v703851 (v089970 γ₀.1 τ) (toR (v886128 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) - v703851 τ v -
    ((x - v407895 (fun i => l i) (toR (v886128 γ₀.1) *ᵥ v) : ℝ) : ℂ), ?_⟩
  rw [v276023, ← H.w931863 hτ _ (w332747 y _), v026315 H d hτ v ((w332747 y _).add (w203570 _))]
  congr 1
  module
theorem w419227 (a : γ ∈ w517287 H Γ n) (b : δ ∈ w517287 H Γ n) (h : p ∈ v003294 g n) : w026888 (δ * γ) p = w026888 δ (w026888 γ p) := by
  obtain ⟨t, e⟩ := (w718370 H w177911 a h).2
  have m := (w276972 H w177911 h).1
  rw [w026888.eq_1 δ, e, ← H.w939312 a.1.1 b.1.1 (w192593 H m t), w889794 H (w419489.mul b.1.1 a.1.1) m,
    w692778 H (H.w688049 (w419489.mul b.1.1 a.1.1) m)]
  rfl
theorem w829228 (h : p ∈ v003294 g n) : w842419 Γ p q ↔ ∃ γ ∈ w517287 H Γ n, q = w026888 γ p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := w054145 w177911 h
  simp only [w842419, w237770, ((w177911 g).1 τ hτ).2, mulVec_add, w200560]
  constructor
  · rintro ⟨γ₀, a, l, rfl⟩
    obtain ⟨γ, b, d⟩ := w976467 (n := n) H a (γ₀.1 *ᵥ l)
    exact ⟨γ, b, (w264106 H d hτ v y).symm⟩
  · rintro ⟨γ, a, rfl⟩
    obtain ⟨γ₀, b, l, x, d⟩ := w784683 H a
    refine ⟨γ₀, b, γ₀⁻¹.1 *ᵥ l, ?_⟩
    rw [w264106 H d hτ, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mulVec]

end w228282.v542856
