import P.M79938
import P.M96787
import P.M67993
import P.M88707

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849
open w581521.v286093 (w680328)
variable {D : w063846}

theorem w924829 : F.w311857 := w442372 w764984 w926741 w172982 w337615
theorem w932159 {V : w508236 D.n} {y : w295602 D.n ℝ} {t t' : w295602 D.n ℤ} (pr : ∀ x ∈ D.X, ‖x‖ ≤ -v027078 D (w729349 (w684624 t')) x) (h : D.w496948 V y)
    (m : w684624 t ∈ V) (o : ∀ x ∈ V, (w684624 t' - w684624 t) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) : ∃ x ∈ D.v460018 V y, w290982 D V t x := by
  obtain ⟨⟨N, d⟩, e, -⟩ := w924829 D V y h
  obtain ⟨v, pj⟩ := (e N).1 d
  obtain ⟨x, hx, -, p⟩ := w763171.v379739 D t' V y N v pr h pj
  have k : (N : ℚ) • w684624 t = w684624 (v *ᵥ t') := sub_eq_zero.1 (v286093.w458269 h (sub_mem (V.smul_mem _ m) (pj.2 t').1) fun a ha => by
    have a1 := (pj.2 t').2 a ha
    have a2 := o a ha
    rw [sub_dotProduct, sub_eq_zero] at a2
    rwa [sub_dotProduct, smul_dotProduct, a2, ← smul_dotProduct, ← sub_dotProduct] at a1)
  exact ⟨x, hx, m, fun a ha z => p a ha (by rw [← k, mulVec_smul, z, smul_zero])⟩

open Polynomial in
theorem w314679 (t₀ : w295602 D.n ℤ) : ∃ c : ℕ, ∀ V y (B : ℕ), D.w496948 V y → w591806 V B → ∃ (l : ℤ) (w : w295602 D.n ℤ), 0 < l ∧ w684624 w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • w684624 t₀ - w684624 w) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  obtain ⟨a, ha⟩ := v569334 (D.n + 1)
  obtain ⟨b, hb⟩ := v036057 D.n
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => max (w825663 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs
  have K1 : ∀ i j, |w825663 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H⟩ := v024928 (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : w508236 (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • w684624 t₀ - p ∘ Fin.succ) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (v580090 (w825663 D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (w684624 t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (w825663 D.L ℚ *ᵥ x) (p 0 • w684624 t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : w295602 (D.n + 1) ℚ) (r : ℤ) (s : w295602 D.n ℤ), p ⬝ᵥ w684624 (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ w684624 s :=
    fun p r s => Fin.sum_univ_succ _
  have w571971 : ∀ {n} (u : w295602 n ℤ), w684624 (-u) = -w684624 u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : w295602 (D.n + 1) ℚ) (s : w295602 D.n ℤ), p ⬝ᵥ w684624 (Fin.cons (t₀ ⬝ᵥ w825663 D.L ℤ *ᵥ s) (-(w825663 D.L ℤ *ᵥ s))) =
      (p 0 • w684624 t₀ - p ∘ Fin.succ) ⬝ᵥ w825663 D.L ℚ *ᵥ w684624 s := fun p s => by
    have w776711 : w825663 D.L ℚ *ᵥ w684624 s = w684624 (w825663 D.L ℤ *ᵥ s) := (w680328 _ _).symm
    have w451517 : ∀ u : w295602 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = w684624 t₀ ⬝ᵥ w684624 u := fun u => by simp [dotProduct, w684624]
    rw [e0, w776711, w451517, w571971, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have w169351 := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ w825663 D.L ℤ *ᵥ s) (-(w825663 D.L ℤ *ᵥ s))) '' {a | w684624 a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(w825663 D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => w236842 (K1 i) q.2
      exact Fin.cases ((w236842 K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      v777704 (W := (v580090 (p 0 • w684624 t₀ - p ∘ Fin.succ)).comap (w825663 D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, w314287, d⟩, -⟩ := w924829 D V y h
  obtain ⟨u, u1, w780697⟩ := d t₀
  obtain ⟨p, p1, p2, w042049⟩ : ∃ p : w295602 (D.n + 1) ℤ, w684624 p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 w314287.ne' : (N : ℚ) ≠ 0) (v777704 (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) w169351
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (w684624 u))).2 ⟨u1, w780697⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [w571971]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 w042049)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) w042049))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩

end w581521.w209888.w417231
