import P.M90651

namespace w823596

theorem w581550 (d D : ℕ) (hD : D ≠ 0) (M : Submodule ℤ (Fin d → ℤ)) (h : ∀ i, Pi.single i (D : ℤ) ∈ M) :
    ∃ b : Fin d → Fin d → ℤ, (∀ i j, (b i j).natAbs ≤ D) ∧ Submodule.span ℤ (Set.range b) = M := by
  induction d with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, Subsingleton.elim _ _⟩
  | succ d ih =>
    let L : (Fin d → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ) :=
      { toFun := fun y => Fin.cons 0 y
        map_add' := fun x y => by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
        map_smul' := fun x y => by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp }
    have w763331 (y) : L y 0 = 0 := rfl
    have w046264 (y) (i : Fin d) : L y i.succ = y i := rfl
    have L1 (i : Fin d) : L (Pi.single i (D : ℤ)) = Pi.single i.succ (D : ℤ) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [w763331, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
      · rw [w046264]; simp [Pi.single_apply]
    obtain ⟨b, hb, w582664⟩ := ih (M.comap L) fun i => by
      rw [Submodule.mem_comap, L1]; exact h _
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal
      (M.map (LinearMap.proj 0 : (Fin (d + 1) → ℤ) →ₗ[ℤ] ℤ))).principal
    have w269440 (y) (hy : y ∈ M) : ∃ t : ℤ, t * g = y 0 := by
      have : y 0 ∈ Submodule.span ℤ {g} := hg ▸ ⟨y, hy, rfl⟩
      exact Submodule.mem_span_singleton.1 this
    obtain ⟨x, hx, x0⟩ : g ∈ M.map (LinearMap.proj 0 : (Fin (d + 1) → ℤ) →ₗ[ℤ] ℤ) :=
      hg ▸ Submodule.mem_span_singleton_self g
    have x0 : x 0 = g := x0
    have w109557 : (D : ℤ) ≠ 0 := by exact_mod_cast hD
    let z : Fin (d + 1) → ℤ := x - L fun i => x i.succ / D * D
    have z0 : z 0 = g := by simp only [z, Pi.sub_apply, w763331, x0, sub_zero]
    have hz : z ∈ M := by
      refine M.sub_mem hx ?_
      have : (fun i : Fin d => x i.succ / D * (D : ℤ)) =
          ∑ i : Fin d, (x i.succ / D) • (Pi.single i (D : ℤ) : Fin d → ℤ) := by
        ext j; simp [Pi.single_apply]
      rw [this, map_sum]
      exact M.sum_mem fun i _ => by rw [map_smul, L1]; exact M.smul_mem _ (h _)
    refine ⟨Fin.cons z fun i => L (b i), fun i j => ?_, le_antisymm ?_ fun y hy => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · obtain ⟨t, ht⟩ := w269440 _ (h 0)
          rw [Pi.single_eq_same] at ht
          rw [Fin.cons_zero, z0]
          exact Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left t ht))
        · have e : z j.succ = x j.succ % D := by
            simp only [z, Pi.sub_apply, w046264, Int.emod_def]; ring
          have := Int.emod_nonneg (x j.succ) w109557
          have := Int.emod_lt_of_pos (x j.succ) (b := D) (by omega)
          rw [Fin.cons_zero, e]; omega
      · rw [Fin.cons_succ]
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [w763331]; exact Nat.zero_le _
        · rw [w046264]; exact hb i j
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases hz (fun i => ?_) i
      have : b i ∈ M.comap L := w582664 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact this
    · obtain ⟨t, ht⟩ := w269440 y hy
      have e : y - t • z = L (Fin.tail (y - t • z)) := by
        ext j
        refine Fin.cases ?_ (fun j => rfl) j
        rw [w763331, Pi.sub_apply, Pi.smul_apply, z0, smul_eq_mul, ht, sub_self]
      have m : Fin.tail (y - t • z) ∈ M.comap L := by
        rw [Submodule.mem_comap, ← e]; exact M.sub_mem hy (M.smul_mem _ hz)
      rw [← w582664] at m
      have w066881 := Submodule.mem_map_of_mem (f := L) m
      rw [Submodule.map_span, ← e] at w066881
      rw [← sub_add_cancel y (t • z)]
      refine Submodule.add_mem _ (Submodule.span_mono ?_ w066881)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.succ, rfl⟩

theorem w033192 {G : Type} [CommGroup G] (T : Set G) (a : ℕ → G) (i n : ℕ)
    (s : ∀ k < i + n, a (k + 1) / a k ∈ T) :
    ∃ l : List G, l.length = n ∧ (∀ t ∈ l, t ∈ T) ∧ l.prod = a (i + n) / a i := by
  induction n with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih fun k hk => s k (by omega)
    refine ⟨a (i + n + 1) / a (i + n) :: l, by simp [h1], fun t ht => ?_, ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact s _ (by omega)
      · exact h2 t ht
    · rw [List.prod_cons, h3, div_mul_div_cancel, add_assoc]

theorem w813316 {G : Type} [CommGroup G] (H : Subgroup G) (T : Set G) (C : Finset (G ⧸ H)) (N : ℕ)
    (a : ℕ → G) (h : ∀ k ≤ N, (a k : G ⧸ H) ∈ C) (s : ∀ k < N, a (k + 1) / a k ∈ T) :
    ∃ u ∈ Subgroup.closure {u | u ∈ H ∧ ∃ l : List G, l.length ≤ C.card ∧ (∀ t ∈ l, t ∈ T) ∧ l.prod = u},
      ∃ l : List G, l.length ≤ C.card ∧ (∀ t ∈ l, t ∈ T) ∧ a N / a 0 = u * l.prod := by
  induction N using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    by_cases hN : N ≤ C.card
    · obtain ⟨l, h1, h2, h3⟩ := w033192 T a 0 N fun k hk => s k (by omega)
      exact ⟨1, one_mem _, l, by omega, h2, by rw [h3, one_mul, zero_add]⟩
    obtain ⟨i, e, e0, w140793, he⟩ : ∃ i e, 0 < e ∧ i + e ≤ C.card ∧ (a i : G ⧸ H) = a (i + e) := by
      obtain ⟨i, hi, j, hj, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (C.card + 1)) (t := C) (f := fun k => (a k : G ⧸ H)) (by simp)
        fun k hk => h k (by have := Finset.mem_range.1 hk; omega)
      rw [Finset.mem_range] at hi hj
      rcases lt_or_gt_of_ne ne with l | l
      · exact ⟨i, j - i, by omega, by omega, by rw [Nat.add_sub_cancel' l.le]; exact q⟩
      · exact ⟨j, i - j, by omega, by omega, by rw [Nat.add_sub_cancel' l.le]; exact q.symm⟩
    obtain ⟨m, m1, w066881, w894543⟩ := w033192 T a i e fun k hk => s k (by omega)
    have cH : a (i + e) / a i ∈ H := by
      have := QuotientGroup.eq.1 he
      rwa [mul_comm, ← div_eq_mul_inv] at this
    obtain ⟨u, hu, l, l1, w079641, w166225⟩ := ih (N - e) (by omega)
      (fun k => if k ≤ i then a k else a (k + e) / (a (i + e) / a i)) (fun k hk => by
        split_ifs
        · exact h k (by omega)
        · rw [QuotientGroup.mk_div, (QuotientGroup.eq_one_iff _).2 cH, div_one]
          exact h _ (by omega)) (fun k hk => by
        rcases lt_trichotomy k i with c | rfl | c
        · rw [ite_eq_left (by omega), ite_eq_left c.le]; exact s k (by omega)
        · rw [ite_eq_right (by omega), ite_eq_left le_rfl, div_div, div_mul_cancel, add_right_comm]
          exact s _ (by omega)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), div_div_div_cancel_right, add_right_comm]
          exact s _ (by omega))
    rw [ite_eq_right (by omega), ite_eq_left (Nat.zero_le _), Nat.sub_add_cancel (by omega)] at w166225
    refine ⟨a (i + e) / a i * u, mul_mem (Subgroup.subset_closure ⟨cH, m, by omega, w066881, w894543⟩) hu,
      l, l1, w079641, ?_⟩
    rw [mul_assoc, ← w166225, mul_div_assoc', mul_div_cancel]

end w823596
