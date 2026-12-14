import P.M82975
set_option autoImplicit false

noncomputable section
namespace w675311.w206172
open NumberField Matrix

theorem w881442 {R : Type} [CommRing R] {n : ℕ} (S : R → Prop) (S0 : S 0) {B : ℝ} (E : R)
    (h1 : ∀ I : Ideal R, E ∈ I → ∃ (x : R) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ B ∧ S x ∧ ∀ y ∈ I, x ∣ t * y) (h2 : ∀ y, ∃ z, S (y - E * z))
    (Λ : Submodule R (Fin n → R)) (hE : ∀ z : Fin n → R, E • z ∈ Λ) :
    ∃ (y : Fin n → Fin n → R) (b : ℕ), (∀ k, y k ∈ Λ) ∧ (∀ k i, S (y k i)) ∧ 0 < b ∧ (b : ℝ) ≤ B ^ n ∧ ∀ x ∈ Λ, b • x ∈ Submodule.span R (Set.range y) := by
  choose ζ hζ using h2
  have ex : ∀ k : Fin n, ∃ y ∈ Λ, (∀ i < k, y i = 0) ∧ (∀ i, S (y i)) ∧ ∃ β : ℕ, 0 < β ∧ (β : ℝ) ≤ B ∧ ∀ z ∈ Λ, (∀ i < k, z i = 0) → ∃ a : R, β • z k = a • y k := fun k => by
    obtain ⟨_, β, ⟨y, hy, rfl⟩, w277002, w747348, s, h⟩ := h1 ((Λ ⊓ Submodule.pi (Set.Iio k) fun _ => ⊥).map (LinearMap.proj k))
      ⟨_, ⟨hE (Pi.single k 1), fun i hi => by simp [Pi.single_eq_of_ne (ne_of_lt (Set.mem_Iio.1 hi))]⟩, by simp⟩
    have z : ∀ i < k, y i = 0 := hy.2
    refine ⟨y - E • fun i => if k < i then ζ (y i) else 0, Λ.sub_mem hy.1 (hE _), fun i hi => by simp [z i hi, hi.not_gt], fun i => ?_, β, w277002, w747348, fun z a b => ?_⟩
    · rcases lt_trichotomy i k with l | rfl | l
      · simpa [z i l, l.not_gt] using S0
      · simpa using s
      · simpa [l] using hζ (y i)
    · obtain ⟨c, hc⟩ := h _ ⟨z, ⟨a, b⟩, rfl⟩
      exact ⟨c, by simpa [mul_comm] using hc⟩
  choose y w223984 y2 w501625 β w277002 w747348 h using ex
  have ind : ∀ j ≤ n, ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ^ j ∧ ∀ x ∈ Λ, (∀ i : Fin n, i + j < n → x i = 0) → b • x ∈ Submodule.span R (Set.range y) := fun j hj => by
    induction j with
    | zero => exact ⟨1, one_pos, by simp, fun x _ z => by rw [show x = 0 from funext fun i => z i i.2, smul_zero]; exact Submodule.zero_mem _⟩
    | succ j ih =>
      obtain ⟨b, c0, c1, hb⟩ := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k : Fin n, k + (j + 1) = n := ⟨⟨n - (j + 1), by omega⟩, Nat.sub_add_cancel hj⟩
      refine ⟨b * β k, Nat.mul_pos c0 (w277002 k), ?_, fun x hx z => ?_⟩
      · rw [Nat.cast_mul, pow_succ]
        exact mul_le_mul c1 (w747348 k) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans c1)
      have z' : ∀ i < k, x i = 0 := fun i hi => z i (by have := Fin.lt_def.1 hi; omega)
      obtain ⟨a, ha⟩ := h k x hx z'
      have m := hb (β k • x - a • y k) (Λ.sub_mem (nsmul_mem hx _) (Λ.smul_mem a (w223984 k))) fun i hi => by
        rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
        rcases (show i ≤ k from Fin.le_def.2 (by omega)).eq_or_lt with e | l
        · rw [e, ha, sub_self]
        · rw [z' i l, y2 k i l, smul_zero, smul_zero, sub_self]
      rw [mul_nsmul', ← sub_add_cancel (β k • x) (a • y k), nsmul_add]
      exact Submodule.add_mem _ m (nsmul_mem (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self k))) _)
  obtain ⟨b, c0, c1, hb⟩ := ind n le_rfl
  exact ⟨y, b, w223984, w501625, c0, c1, fun x hx => hb x hx fun i hi => by omega⟩

theorem v044035 (w281353 : w341306.w625984) {K : Type} [Field K] [NumberField K] {N M D : ℕ} (g : GL (Fin N) K) (w109557 : 0 < D) (S : K → Prop) (S0 : S 0) {B : ℝ}
    (h1 : ∀ I : Ideal (𝓞 K), ((D ^ 2 : ℕ) : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ B ∧ S x ∧ ∀ y ∈ I, x ∣ t * y)
    (h2 : ∀ y : 𝓞 K, ∃ z : 𝓞 K, S ((y - (D ^ 2 : ℕ) * z : 𝓞 K) : K))
    (hg : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i j, (D : K) * g.val i j ∈ O ∧ (D : K) * (g⁻¹).val i j ∈ O) :
    ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ B ^ N ∧ (∀ O : ValuationSubring K, O.valuation ((M * t : ℕ) : K) = 1 →
      ∀ i j, (g * γ).val i j ∈ O ∧ ((g * γ)⁻¹).val i j ∈ O) ∧ ∀ i j, S ((D : K) * γ.val i j) := by
  have D' : (D : K) ≠ 0 := Nat.cast_ne_zero.2 w109557.ne'
  have int : ∀ (O : ValuationSubring K) (a : 𝓞 K), (a : K) ∈ O := fun O a =>
    (w281353.1 K 1 a one_pos).2 ⟨0, by simpa using a.isIntegral_coe⟩ O (by simp)
  let Λ : Submodule (𝓞 K) (Fin N → 𝓞 K) :=
    { carrier := {w | ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, ∑ j, g.val i j * (algebraMap (𝓞 K) K (w j) / D) ∈ O}
      zero_mem' := fun O _ i => by simp
      add_mem' := fun {a b} ha hb O h i => by
        simp only [Pi.add_apply, map_add, add_div, mul_add, Finset.sum_add_distrib]
        exact add_mem (ha O h i) (hb O h i)
      smul_mem' := fun c a ha O h i => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_div_assoc, mul_left_comm (g.val _ _), ← Finset.mul_sum]
        exact mul_mem (int O c) (ha O h i) }
  have hE : ∀ z : Fin N → 𝓞 K, ((D ^ 2 : ℕ) : 𝓞 K) • z ∈ Λ := fun z O h i => sum_mem fun j _ => by
    have : g.val i j * (algebraMap (𝓞 K) K ((((D ^ 2 : ℕ) : 𝓞 K) • z) j) / D) = D * g.val i j * algebraMap (𝓞 K) K (z j) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, Nat.cast_pow, map_pow]
      field_simp
    rw [this]
    exact mul_mem (hg O h i j).1 (int O _)
  obtain ⟨y, b, w223984, y2, w277002, w747348, hb⟩ := w881442 (fun a : 𝓞 K => S a) S0 _ h1 h2 Λ hE
  have b' : (b : K) ≠ 0 := Nat.cast_ne_zero.2 w277002.ne'
  let Γ : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => algebraMap (𝓞 K) K (y j i) / D
  have key : ∀ x ∈ Λ, ∃ a : Fin N → 𝓞 K, ∀ i, ∑ j, Γ i j * algebraMap (𝓞 K) K (a j) = b * (algebraMap (𝓞 K) K (x i) / D) := fun x hx => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hb x hx)
    refine ⟨a, fun i => ?_⟩
    have := congrArg (algebraMap (𝓞 K) K) (congrFun ha i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, nsmul_eq_mul, map_natCast] at this
    rw [← mul_div_assoc, ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by simp only [Γ, of_apply]; ring
  have hu : IsUnit Γ := by
    choose a ha using fun j => key _ (hE (Pi.single j 1))
    refine IsUnit.of_mul_eq_one (Matrix.of fun i j => algebraMap (𝓞 K) K (a j i) / (b * D)) (Matrix.ext fun i j => ?_)
    simp only [mul_apply, of_apply, ← mul_div_assoc, ← Finset.sum_div, ha]
    by_cases e : i = j
    · subst e
      rw [one_apply_eq]
      simp
      field_simp
    · simp [e]
  obtain ⟨γ, eγ⟩ := hu
  refine ⟨γ, b, w277002, w747348, fun O h i j => ?_, fun i j => ?_⟩
  · have l : ∀ n : ℕ, O.valuation (n : K) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (natCast_mem O n)
    rw [Nat.cast_mul, map_mul] at h
    have hM : O.valuation (M : K) = 1 := le_antisymm (l M) (h ▸ mul_le_of_le_one_right' (l b))
    have hb : O.valuation (b : K) = 1 := by rwa [hM, one_mul] at h
    have M0 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
    refine ⟨by rw [Units.val_mul, eγ, mul_apply]; exact w223984 j O hM i, ?_⟩
    choose e he using fun l => (w281353.1 K M (D * (g⁻¹).val l j) M0).1 fun O h => (hg O h l j).2
    have w681963 : ∀ l, IsIntegral ℤ ((M : K) ^ (∑ l, e l) * (D * (g⁻¹).val l j)) := fun l => by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      rw [hc, pow_add, mul_assoc]
      exact ((isIntegral_natCast M).pow c).mul (he l)
    generalize ∑ l, e l = E at w681963
    have w269440 : ∀ l, algebraMap (𝓞 K) K ⟨_, w681963 l⟩ / D = (M : K) ^ E * (g⁻¹).val l j := fun l => by
      show (M : K) ^ E * (D * (g⁻¹).val l j) / D = _
      field_simp
    obtain ⟨a, ha⟩ := key (fun l => ⟨_, w681963 l⟩) fun O' _ i => by
      simp only [w269440, mul_left_comm (g.val _ _), ← Finset.mul_sum]
      rw [← mul_apply, Units.mul_inv, one_apply]
      exact mul_mem (pow_mem (natCast_mem O' M) _) (by split_ifs; exacts [one_mem _, zero_mem _])
    have k : (b : K) * (M : K) ^ E * ((g * γ)⁻¹).val i j = algebraMap (𝓞 K) K (a i) := by
      have w456038 : (γ⁻¹).val *ᵥ (γ.val *ᵥ fun l => algebraMap (𝓞 K) K (a l)) = fun l => algebraMap (𝓞 K) K (a l) := by
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      rw [← congrFun w456038 i, _root_.mul_inv_rev, Units.val_mul, mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := ha l
      rw [w269440, ← eγ] at this
      show _ = _ * ∑ j, γ.val l j * _
      rw [this]
      ring
    have v := (O.valuation_le_one_iff _).2 (int O (a i))
    rw [RingOfIntegers.coe_eq_algebraMap, ← k, map_mul, map_mul, map_pow, hM, hb, one_pow, one_mul, one_mul] at v
    exact (O.valuation_le_one_iff _).1 v
  · have : (D : K) * γ.val i j = (y j i : K) := by
      rw [eγ]
      exact mul_div_cancel₀ _ D'
    rw [this]
    exact y2 j i

end w675311.w206172
