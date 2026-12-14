import P.M22251

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.A
open MvPolynomial Module

theorem w695023 {e : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : Fin (e + 1) → R} {δ 𝔇 d}
    (h : w283858 V x δ 𝔇 d) {a w n : ℕ} (w579066 : 0 < w) (l : a * w ^ e * (e + 2) ^ (e + 1) ≤ n)
    (b : ∀ k n (f : Fin n → R), (∀ i, f i ∈ V k) → LinearIndependent ℂ f → n ≤ a * (w * k + 1) ^ e) :
    w879198 x (⨆ k, V k : Submodule ℂ R) n := fun f m => by_contra fun c => by
  letI : Algebra (MvPolynomial (Fin (e + 1)) ℂ) R := (aeval x).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) R := .of_algebraMap_eq fun c => ((aeval x).commutes c).symm
  have r : ∀ K, ∀ k ≤ K, Module.rank ℂ (partialSups V k) ≤ ((k + 1) * (a * (w * K + 1) ^ e) : ℕ) := fun K k l => by
    have o : ∀ k ≤ K, Module.rank ℂ (V k) ≤ (a * (w * K + 1) ^ e : ℕ) := fun k l => rank_le fun s i =>
      (b k _ (fun j => (s.equivFin.symm j).1.1) (fun j => Subtype.property _)
        ((i.comp _ s.equivFin.symm.injective).map' _ (V k).ker_subtype)).trans (by gcongr)
    induction k with
    | zero => rw [partialSups_zero, zero_add, one_mul]; exact o 0 l
    | succ k ih =>
      rw [partialSups_add_one, add_one_mul (k + 1), Nat.cast_add]
      exact (Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add (ih (by omega)) (o _ l))
  choose k hk using fun i => (Submodule.mem_iSup_of_chain (partialSups V) (f i)).1 ((iSup_partialSups_eq V).ge (m i))
  obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
  have li := linearIndependent_smul ((basisMonomials (Fin (e + 1)) ℂ).linearIndependent.comp
    (fun ν : Fin (e + 1) → Fin (K + 1) => Finsupp.equivFunOnFinite.symm fun i => (ν i).1) fun _ _ e => funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i))
    (Fintype.linearIndependent_iff.2 fun P p => congrFun (by_contra fun n => c ⟨P, n, p⟩ : P = 0))
  have mem : ∀ (ν : Fin (e + 1) → Fin (K + 1)) i, aeval x (monomial (Finsupp.equivFunOnFinite.symm fun i => (ν i).1) (1 : ℂ)) * f i ∈
      partialSups V ((e + 2) * K) := fun ν i => partialSups_le V (k i) (Submodule.comap (LinearMap.mulLeft ℂ _) _)
    (fun j l u m => le_partialSups_of_le V (by
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => (ν i).1) K fun i _ => Nat.le_of_lt_succ (ν i).2
      have := hK ⟨i, rfl⟩
      simp only [Finsupp.degree_eq_sum, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at *
      linarith) (h.w779923.2.2 _ _ _ (w583846 h _) _ m)) (hk i)
  have := (LinearIndependent.of_comp (v := fun p : _ × _ => (⟨_, mem p.1 p.2⟩ : partialSups V ((e + 2) * K)))
    (Submodule.subtype _) li).cardinal_le_rank.trans (r _ _ le_rfl)
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at this
  refine (Nat.lt_succ_of_le l).not_ge (Nat.le_of_mul_le_mul_left (this.trans ?_) (by positivity))
  calc _ ≤ (e + 2) * (K + 1) * (a * (w * ((e + 2) * (K + 1))) ^ e) := by gcongr <;> nlinarith
    _ = _ := by rw [mul_pow, mul_pow]; ring
theorem w053241 {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I] (T : Subalgebra ℂ R) (v : I → R) (h : ∀ m, ∑ i, v i ^ m ∈ T)
    (j : ℕ) : ((Finset.univ.val.map v).map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ T := by
  have k : ∀ n, aeval v (esymm I ℂ n) ∈ T := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    obtain rfl | n0 := eq_or_ne n 0
    · simp
    refine (T.toSubmodule.smul_mem_iff (Nat.cast_ne_zero.2 n0 : (n : ℂ) ≠ 0)).1 ?_
    rw [Subalgebra.mem_toSubmodule, ← map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum]
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, psum, aeval_X]
    exact mul_mem (pow_mem (neg_mem T.one_mem) _) (sum_mem fun a m => mul_mem (mul_mem (pow_mem (neg_mem T.one_mem) _)
      (ih _ (Finset.mem_filter.1 m).2)) (h _))
  obtain l | l := le_or_gt j (Finset.univ.val.map v).card
  · rw [Multiset.prod_X_sub_C_coeff _ l, ← aeval_esymm_eq_multiset_esymm I ℂ]
    exact mul_mem (pow_mem (neg_mem T.one_mem) _) (k _)
  · nontriviality R
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _).trans_lt l)]
    exact zero_mem T

theorem w884758 {S : w911996} (cn : w964983.w731612) (w130284 : v783488.w832119) (w264027 : w343185) (w162415 : w290664 S) : w214240 S := fun n => by
  obtain ⟨c, hc⟩ := w455305 (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h x _ w807418 ch dl _ => ?_⟩
  obtain ⟨lv, w234606⟩ := ch.w499190
  have w166225 := lv.2.2.1.trans lv.2.2.2
  have w057762 : ∀ Γ, w209888.w816164 D Γ M → ∃ δ, w283858 (w541248 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := w162415 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.w325679, l, w234606⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, w224354⟩, _, w080042⟩ := And.intro (w057762 _ ⟨lv.1, lv.2.1, le_rfl, w166225⟩) (w057762 _ ⟨lv.1, lv.2.1, w166225, le_rfl⟩)
  have ext : ∀ {a b : w682062 D M w}, (∀ y t, w133477 y t a = w133477 y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨w579066, w247127, -⟩ := v115716 ch
  obtain ⟨_, Δ, z, w528165, em, -⟩ := ch.emb
  have w293545 : ∀ N, 0 < N → D.w499190 N ≤ D.w499190 3 → ∀ k n (f : Fin n → w682062 D M w), (∀ i, f i ∈ w541248 M w (D.w499190 N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.v426578 D := fun N w314287 l k n f m i =>
    em.dim N _ n (fun i => v688623 (f i)) w314287 (fun i => (((w264027 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom w264027 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [w735686 y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, f670928⟩ := v874003 (w := w) cn w130284 w264027 ⟨lv.1, lv.2.1, w166225, le_rfl⟩
  have en := (w221502 D).trans w807418
  have y2 := w234606.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.v426578 D * (W.v426578 D + 2) ^ (W.v426578 D + 1), le_trans ?_ (hc Y y2), fun f _ => w695023 w224354 w579066 ?_
    (w293545 M lv.1 w166225) f fun _ => (w264027 D M w).2.2.1.ge trivial, (⨆ k, w541248 M w (D.w499190 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 w080042.w779923.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (w080042.w779923.2.1 i),
    w695023 w080042 w579066 le_rfl (w293545 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg w247127 _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.v426578 D * (W.v426578 D + 2) ^ (W.v426578 D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (w080042.w779923.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ w541248 M w (D.w499190 M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, w209888.w771673.w618240 lv.2.2.1 a, b⟩) m
  choose v w573381 using (f670928 k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (w573381 i₀ y t).trans (e₀ k r m y t)⟩,
    w053241 _ v fun j => ?_⟩
  obtain ⟨u, u1, w780697⟩ := (f670928 _ _ (w334639 w224354 m j)).1
  exact (ext fun y t => by simp only [w780697, map_sum, map_pow, w573381] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1

end w581521.w873567.A
