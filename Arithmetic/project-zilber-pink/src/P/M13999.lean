import P.M76490

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
variable {n : ℕ} {D : w063846}

theorem w280287 (γ : w473129 n) : w093127 (w277309 γ) = w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w083786 (A B : w427199 n ℚ) : w093127 (A * B) = w093127 A * w093127 B := w932100 A B

theorem v282031 {Γ : Subgroup (w473129 D.n)} {Y : ℕ} (v : w816164 D Γ Y) : ∃ R : Finset (w473129 D.n), R.card ≤ Y ∧ ∀ γ ∈ D.w499190 3, ∃ δ ∈ R,
    δ ∈ D.w499190 3 ∧ δ * γ ∈ Γ := by
  classical
  have : Finite (D.w499190 3 ⧸ Γ.subgroupOf (D.w499190 3)) := Nat.finite_of_card_ne_zero v.2.1.ne'
  have := Fintype.ofFinite (D.w499190 3 ⧸ Γ.subgroupOf (D.w499190 3))
  exact ⟨Finset.univ.image fun q : D.w499190 3 ⧸ Γ.subgroupOf (D.w499190 3) => (q.out⁻¹).1,
    Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans_le v.2.2), fun γ m =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), Subtype.prop _,
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Γ.subgroupOf (D.w499190 3)) (QuotientGroup.mk ⟨γ, m⟩))⟩⟩

theorem w848862 (w : w264673) : w139441 fun c D X => 0 < c ∧ ∀ Z y, w739545 D Z y → ∃ P, w676976 D y P ((X + Z + 2) ^ c) := fun n =>
  let ⟨c, w⟩ := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [w011331, ← w564210]
      exact (a i).trans (w487574 Y c.le_succ)⟩⟩⟩

theorem w527623 (l : D.n ≤ n) {T : ℝ} (t : 2 ≤ T) : ∃ s : Finset (w427199 D.n ℚ × w295602 D.n ℝ),
    (s.card : ℝ) ≤ T ^ (e2 n + (w221971 n + 3 * n + 4 + 3) * (3 * (n * n))) ∧ ∀ (B : ℕ) α x P, B ≤ T → D.v463352 D α → w921278 B α →
      w039537 α x = x → w676976 D x P T → ∃ γ ∈ D.w499190 3, ∃ p ∈ s, p.1 * w277309 γ = w277309 γ * α ∧ w039537 p.1 p.2 = p.2 ∧ w056596 D (1 / B) p.2 (v089970 γ x) := by
  classical
  obtain ⟨S, c1, c2⟩ := v500975 l t (A := {p : (w427199 D.n ℚ × w295602 D.n ℝ) × w473129 D.n × ℕ // w676976 D p.1.2 p.2.1 T ∧ N.v298013 D (w093127 p.1.1) ∧
      w093127 p.1.1 *ᵥ p.1.2 = p.1.2 ∧ p.2.2 ≤ T ∧ ∀ i j, (p.1.1 i j).den ∣ p.2.2}) (ι := Fin 3 × Fin D.n × Fin D.n)
    (·.1.1.2) (·.1.2.1) (·.2.1) (fun a p => ![(a.1.2.2 : ℝ), (w007793 a.1.2.1).repr ((a.1.2.2 : ℝ) • w093127 a.1.1.1 *ᵥ w007793 a.1.2.1 p.2.1) p.2.2,
      T ^ (n + 2) * (w007793 a.1.2.1).repr a.1.1.2 p.2.1] p.1) (N := fun _ => T ^ (w221971 n + 3 * n + 4))
    (fun _ => pow_nonneg (by linarith) _) (by
      rintro ⟨⟨⟨α, x⟩, P, q⟩, s, a, e, b, -⟩ ⟨c, i, j⟩
      have k := w977868 t q.cast_nonneg (b.trans_eq (pow_one T).symm)
      fin_cases c
      · exact w085426 t k (by omega)
      · have := w187285 a x (w007793 P i) (w007793 P i)
        rw [e] at this
        exact w085426 t (s.w074208 l ((w857025 _ _).trans_le (w052607 t k (this.trans_le (s.v122109 i)) ((w130284 s.1).w374192 _))) j) (by omega)
      · exact w085426 t (s.v749107 l _ i) (by omega))
  refine ⟨S.image (·.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun B α x P b a ⟨q, q0, w087246, d⟩ e s => ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact w052607 t le_rfl (w612665 t _ (by gcongr)) (by positivity)
  obtain ⟨⟨⟨⟨α', x'⟩, P', q'⟩, s', a', e', b', d'⟩, m, v, k⟩ := c2 ⟨((α, x), P, q), s, (w873925 a).1, e, (Nat.cast_le.2 w087246).trans b, d⟩
  dsimp only at v
  have r := w314604 v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((w083786 _ _).trans
    (.trans ?_ (w083786 _ _).symm)), e', s'.1, (w128473 _ _ _).ge.trans (w799273 (r.2 x s.1) (P := P') (sq_nonneg _)
      (R := fun _ => T ^ (n + 2)) (fun i => ?_) fun i => ?_).1⟩
  · rw [w280287]
    refine toLin'.injective ((w007793 P).ext fun i => (w007793 P').ext_elem fun j => ?_)
    have w456038 : (q' : ℝ) = q := w877969 ⟨q', rfl⟩ ⟨q, rfl⟩ (k (0, i, j))
    have w475049 := w877969 (w188514 (w627196 d' (w386199 i)) j) (w188514 (w627196 d (w386199 i)) j) (k (1, i, j))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, w456038] at w475049
    simp only [toLin'_apply, ← mulVec_mulVec, w295511, w957068]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') w475049
  · rw [v089970, w957068]
    exact k (2, i, i)
  · have w858269 : (0 : ℝ) < B := Nat.cast_pos.2 (q0.trans_le w087246)
    rw [← w295511 (P := P), w187285 r.1, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos w858269 2), ← pow_mul]
    exact (w052607 t (w977868 t w858269.le (b.trans_eq (pow_one T).symm)) (o097893 l t ((w130284 s.1).w374192 _) (s.v122109 i))
      (mul_nonneg (sq_nonneg _) ((w130284 s.1).w374192 _))).trans (w487574 t (by omega))

theorem w361913 (w : w264673) : w008321 := fun n => by
  classical
  obtain ⟨c, w⟩ := w848862 w n
  refine ⟨1 + c * (e2 n + (w221971 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w277002 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := w527623 l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := v282031 v
  refine ⟨(R ×ˢ S).image fun p => (w277309 p.1 * p.2.1 * w277309 p.1⁻¹, v089970 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, w694113, w033666⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := w314604 g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ w694113, ?_⟩
  · show w656176 ℚ δ * p.1 * w656176 ℚ δ⁻¹ * w656176 ℚ (δ * γ) = w656176 ℚ (δ * γ) * α
    rw [mul_assoc, ← w283727, inv_mul_cancel_left, w283727, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show w093127 _ *ᵥ w656176 ℝ δ *ᵥ p.2 = w656176 ℝ δ *ᵥ p.2
    rw [w083786, w083786, w280287, w280287, mulVec_mulVec, mul_assoc, (w619373 δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← w128473, ← w187285 r.1, mulVec_sub] at w033666
    rw [← w128473, v286093.w963817]
    exact w033666

theorem w203253 : w879594 := fun _ => w361913

end w581521.w926680.U
