import P.M88619

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w123324
open Matrix L
open w692049 (w962158 w277309)
open W (w039537 v699051)
variable {D : w063846} {M N : ℕ}
section
variable {δ w : w476069 D.n} (g : w837581 D M δ w) {q q' : w476069 D.n}
theorem w870976 (l : w682678) : w990568 D M l ≤ g.K' l := by rw [w990568, w873033 g.pos.2.1]; exact (g.lo l).w499190.2.2.1
theorem w348261 (l : w682678) : w488775 (w972854 l) ‖(M : ℚ_[l])‖⁻¹ (g.t l) := by rw [w873033 g.pos.2.1, inv_inv]; exact (g.lo l).w499190.2.2.2.2
theorem w951674 : q ∈ g.Γ.map w858857 ↔ q ∈ Q D ∧ ∀ l : w682678, w733344 l q ∈ g.K' l := by
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨((w257436 three_pos dvd_rfl).1 ⟨γ, h.1, rfl⟩).1, Subgroup.mem_iInf.1 h.2⟩
  · obtain ⟨γ, h, rfl⟩ := (w257436 three_pos dvd_rfl).2 ⟨a, fun l => (g.lo l).w499190.1 (b l)⟩
    exact ⟨γ, ⟨h, Subgroup.mem_iInf.2 b⟩, rfl⟩
theorem w441847 : w209888.w816164 D g.Γ M := ⟨g.pos.2.1, g.pos.2.2.1, fun γ h => by
  obtain ⟨a, b⟩ := (w257436 g.pos.2.1 g.pos.2.2.1).1 ⟨γ, h, rfl⟩
  exact ⟨Subgroup.closure_mono (fun _ h => by exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 g.pos.2.2.1).trans (h.2 i j)⟩) h,
    Subgroup.mem_iInf.2 fun l => w870976 g l (b l)⟩, inf_le_left⟩
theorem w195107 (h : q ∈ g.w421579) : w962158 M q.1 := (w039603 g.pos.2.1).1 fun l => by
  obtain ⟨k, a, b⟩ := h.2 l
  simpa [mul_assoc] using w267958 (w267958 (w824847 ((g.lo l).w499190.2.1 a)) (w348261 g l) one_pos.le (by positivity)) (w824847 ((g.lo l).w499190.1 b))
    (by positivity) one_pos.le
end
def v500975 (M N : ℕ) (q : w476069 D.n) : w427199 D.n (ZMod N) := fun i j => ((M * q.1 i j : ℚ).num : ZMod N)
theorem w890947 {q q' : w476069 D.n} (a : q ∈ Q D) (a' : q' ∈ Q D) (b : w962158 M q.1) (b' : w962158 M q'.1) {N' : ℕ} (d : N * M ^ 2 ∣ N')
    (e : v500975 M N' q' = v500975 M N' q) (l : w682678) : w733344 l (q'⁻¹ * q) ∈ w990568 D N l := by
  have t : ∀ {q q' : w476069 D.n}, w962158 M q.1 → w962158 M q'.1 → v500975 M N' q' = v500975 M N' q →
      w779333 (w972854 l) ‖(N : ℚ_[l])‖ ((w733344 l (q'⁻¹ * q)).1 - 1) := fun {q q'} b b' e => by
    have o := w285094 (p := l) b.1
    have := ((w039603 b.1).2 b' l).2.mul (s := ‖(N : ℚ_[l])‖ * ‖(M : ℚ_[l])‖) (B := (w733344 l q).1 - (w733344 l q').1) (fun i j => ?_)
      (by positivity) (by positivity)
    · rw [mul_sub, Units.inv_mul] at this
      rw [map_mul, map_inv]
      exact w867180 this (le_of_eq (by field_simp))
    obtain ⟨-, -, A, -, p, -⟩ := b
    obtain ⟨-, -, A', -, p', -⟩ := b'
    replace p : (A i j : ℚ) = M * q.1 i j := congrFun₂ p i j
    replace p' : (A' i j : ℚ) = M * q'.1 i j := congrFun₂ p' i j
    have e := congrFun₂ e i j
    rw [v500975, v500975, ← p, ← p', Rat.num_intCast, Rat.num_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨c, e⟩ := (Int.natCast_dvd_natCast.2 d).trans e
    have : (M : ℚ_[l]) * ((q.1 i j : ℚ_[l]) - q'.1 i j) = M * (N * M * c) := by
      have : (M : ℚ) * (q.1 i j - q'.1 i j) = M * (N * M * c) := by rw [mul_sub, ← p, ← p', ← Int.cast_sub, e]; push_cast; ring
      exact_mod_cast this
    change ‖(q.1 i j : ℚ_[l]) - q'.1 i j‖ ≤ _
    rw [mul_left_cancel₀ (norm_pos_iff.1 o) this, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)
  refine w364907 (norm_nonneg _) (w539718 _) (w645347 (mul_mem (inv_mem a') a) l) (t b b' e) ?_
  rw [← map_inv, _root_.mul_inv_rev, inv_inv]
  exact w944175 (t b' b e.symm) (w539718 _)
theorem w078232 [NeZero N] : Fintype.card (w427199 D.n (ZMod N)) = N ^ D.n ^ 2 :=
  (Fintype.card_congr of.symm).trans (by simp [← pow_mul, sq])
theorem v302180 {α β : Type} [Fintype β] (S : Set α) (f : α → β) : ∃ R : Finset α, ↑R ⊆ S ∧ R.card ≤ Fintype.card β ∧
    ∀ a ∈ S, ∃ b ∈ R, f b = f a := by
  classical
  obtain ⟨R, a, b, c⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) S (f '' S).toFinset (by simp [Set.SurjOn])
  exact ⟨R, a, Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) b, fun x m =>
    Finset.mem_image.1 (c ▸ Set.mem_toFinset.2 ⟨x, m, rfl⟩)⟩
theorem w672876 (w628094 : w394847) : w486235 := fun D M δ w g => by
  classical
  have m := g.pos.2.1
  have : NeZero (M ^ 3) := ⟨by positivity⟩
  have ce : ∀ q ∈ g.w421579, ∀ q' ∈ g.w421579, v500975 M (M ^ 3) q' = v500975 M (M ^ 3) q → ∀ l : w682678, w733344 l (q'⁻¹ * q) ∈ g.K' l := fun q a q' a' e l =>
    w870976 g l (w890947 a.1 a'.1 (w195107 g a) (w195107 g a') (dvd_of_eq (by ring)) e l)
  obtain ⟨R, r1, r2, w080042⟩ := v302180 g.w421579 (v500975 M (M ^ 3))
  obtain ⟨q₀, w617143, w020316⟩ := g.q0
  choose 𝒮 s1 s2 using fun l => (g.lo l).sp
  have ex : ∀ k : ∀ l : g.T, 𝒮 l, ∃ q ∈ g.w421579, ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * w733344 l.1 q ∈ g.K' l := fun k => by
    choose u u1 w780697 using fun l : g.T => (s2 l _ (k l).2).2.1
    obtain ⟨q, w087246, w105579⟩ := w628094 D g.pos.1 g.T (fun l => if h : l ∈ g.T then (u ⟨l, h⟩)⁻¹ else 1) (M * M ^ 2) (by positivity)
      (fun l h => by rw [dite_eq_left h]; exact inv_mem (u1 ⟨l, h⟩)) fun l h => dite_eq_right h
    have t := fun l => mul_mem (w870976 g l (w823042 m (g.lo l).w499190.2.2.2.1 (w348261 g l) (w105579 l))) (w020316 l)
    have t' : ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * w733344 l.1 (q * q₀) ∈ g.K' l := fun l => by
      convert mul_mem (inv_mem (w780697 l)) (t l) using 1
      rw [dite_eq_left l.2, map_mul]; group
    refine ⟨_, ⟨mul_mem w087246 w617143, fun l => ?_⟩, t'⟩
    by_cases h : l ∈ g.T
    · exact ⟨_, (s2 l _ (k ⟨l, h⟩).2).1, t' ⟨l, h⟩⟩
    · refine ⟨1, one_mem _, ?_⟩
      convert t l using 1
      rw [dite_eq_right h, map_mul]; group
  choose f f1 f2 using ex
  have sp : ∀ k k', (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧ (w733344 l (f k'))⁻¹ * d * w733344 l (f k) ∈ w513889 D.L l) → k = k' :=
    fun k k' h => funext fun l => Subtype.ext <| by
      obtain ⟨d, a, b, c⟩ := h l l.2
      refine (s2 l _ (k l).2).2.2 _ (k' l).2 d a b ?_
      convert mul_mem (mul_mem ((g.lo l).w499190.1 (f2 k' l)) c) (inv_mem ((g.lo l).w499190.1 (f2 k l))) using 1
      group
  have w842588 : Function.Injective (v500975 M (M ^ 3) ∘ f) := fun k k' e => sp k k' fun l _ => ⟨1, one_mem _, one_mul _, by
    rw [mul_one, ← map_inv, ← map_mul]; exact (g.lo l).w499190.1 (ce _ (f1 k) _ (f1 k') e.symm l)⟩
  have w582664 : ↑(Finset.univ.image f) ⊆ g.w421579 := fun q a => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 a; exact f1 k
  refine ⟨w441847 g, fun _ => w195107 g, R ∪ Finset.univ.image f, _, Finset.subset_union_right, ?_, ?_, fun q a => ?_, ⟨w582664, ?_⟩, ?_⟩
  · rw [Finset.coe_union]; exact Set.union_subset r1 w582664
  · rw [two_mul, pow_mul, ← w078232]
    exact (Finset.card_union_le _ _).trans (add_le_add r2 (Finset.card_image_le.trans (Fintype.card_le_of_injective _ w842588)))
  · obtain ⟨q', b, e⟩ := w080042 q a
    exact ⟨q', Finset.mem_union_left _ b, (w951674 g).2 ⟨mul_mem (inv_mem (r1 b).1) a.1, ce q a q' (r1 b) e⟩⟩
  · simp only [Finset.forall_mem_image]
    exact fun k _ k' _ h => congrArg f (sp k k' h)
  · rw [Finset.card_image_of_injective _ w842588.of_comp, Finset.card_univ, Fintype.card_pi, ← g.T.prod_coe_sort]
    exact Finset.prod_congr rfl fun l _ => (Fintype.card_coe _).trans (s1 l)
end w581521.w608183.w123324
