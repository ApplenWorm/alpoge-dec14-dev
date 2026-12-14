import P.M28955

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)

section
variable {κ : Type} {n N : ℕ} {α : Fin n → κ →₀ ℕ}
theorem w388114 (x : κ → ℂ) (a : Fin n →₀ ℕ) : w097175 (v454453 α x) a = w097175 x (linearCombination ℕ α a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, w127881, w127881, h, h']
  | single i e => rw [Finsupp.linearCombination_single, w571072, w096916]; rfl
theorem w707902 (h : ∀ i, degree (α i) = N) (a : Fin n →₀ ℕ) : degree (linearCombination ℕ α a) = degree a * N := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, map_add, map_add, h, h', add_mul]
  | single i e => rw [Finsupp.linearCombination_single, map_nsmul, h, Finsupp.degree_single, smul_eq_mul]
theorem rep (a : Fin n →₀ ℕ) : ∀ e, degree a = e → ∃ j : Fin e → Fin n, linearCombination ℕ α a = ∑ i, α (j i) := by
  induction a using Finsupp.induction_linear with
  | zero => rintro _ rfl; exact ⟨Fin.elim0, by simp⟩
  | add a b h h' =>
    rintro _ rfl
    obtain ⟨j, hj⟩ := h _ rfl
    obtain ⟨j', hj'⟩ := h' _ rfl
    rw [map_add, map_add]
    exact ⟨Fin.append j j', by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hj, hj']⟩
  | single i e =>
    rintro _ rfl
    exact ⟨fun _ => i, by simp⟩
end

theorem v563462 (l : w326116) (w747348 : w971503) {T : w300491 (g + r)} (h : T ∈ w982834 g r) {s : w570889 r → ℂ} (s0 : ∀ o, s o ≠ 0) :
    ∃ T' ∈ w982834 g r, ∃ t : ℂ, (fun k => s k.1 * co M T k) = t • co M T' := by
  choose w hw using fun o => (⟨_, w967139 (s0 o)⟩ : ∃ w, ex w = s o)
  obtain ⟨S, w419095, e⟩ := w409413 w
  refine ⟨_, (w933235 l w747348 h w419095).1, ex (w none), funext fun k => ?_⟩
  rw [Pi.smul_apply, (w933235 l w747348 h w419095).2, ← hw, e, w958366, smul_eq_mul, mul_assoc]

theorem w934309 (G : w486896) (l : w326116) (w747348 : w971503) (good : w101002) (w841755 : w701186) (cl : w473844) : w559053 := by
  refine fun g => w143928.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 w419095 => ?_
  classical
  have b := w841755 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := w870592 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (w570889 r → ℤ) →ₗ[ℤ] (w354531 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ w354531 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (w247873 g r M →₀ ℕ) := {β | ∀ v ∈ w354531 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (w570889 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [w667225, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have w314287 : 0 < Fintype.card (w570889 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (w570889 r) * (K + 1) = N at dA w314287
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, w899098⟩ : ∃ α : Fin n → w247873 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', w843587 𝔲 (α i) (α i') := fun i i' => w700094.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : w570889 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => w899098 (v504839 c fun _ => K + 1) fun v _ => by rw [w547725, w129484]
  choose ι hι using fun c (k : w247873 g r M) => w899098 (v504839 c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [w547725, map_add, w129484, w749801, up]
  choose w530770 hp using fun c i => w899098 (v504839 c (w236842 (α i))) fun v h => by rw [← hα i v h, w547725, w129484, w547725]
  have w463762 : ∀ c β, β + degree β • α (i₀ c) = v504839 c (w236842 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, w749801, w854069]
      conv_lhs => rw [← up k.1]
      simp only [map_add, w854069, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (w570889 r → ℤ)), ∃ (m : ℕ) (d : w570889 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ v504839 c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (w570889 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : w570889 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ v504839 c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := w899098 (v504839 c fun o => (K + 1 + a o).toNat) fun v w573381 => by
        rw [w547725, w129484, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v w573381, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', w860464, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, w860464]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have w469138 : ∀ {x : w247873 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, w097175 x (v504839 c d) ≠ 0 := fun h d => by
    rw [w099328]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ w982834 g r, ∀ s : Finset (w247873 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, w843587 𝔲 β β') →
      ∃ (γ : w247873 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : w570889 r → ℕ), ∀ o, w236842 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (w236842 β₀), fun o => _ - w236842 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (v504839 c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (w236842 β o : ℤ) - w236842 β₀ o) ((hφ _).2 fun v w573381 => by
        have := w700094.1 (hs β hβ β₀ hβ₀) v w573381
        rw [w547725, w547725, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : v504839 c (w236842 β) + v504839 c d₀ + m • α (i₀ c) = v504839 c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + v504839 c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = v504839 c (w236842 β) + v504839 c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [w463762]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨v504839 c d₀ + m • α (i₀ c), degree z₀, w646339.1 (by
      rw [w127881, w571072, h₀]; exact mul_ne_zero (w469138 hc _) (pow_ne_zero _ (w469138 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right w314287 ?_)
    rw [← w707902 dg, ← w707902 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : w570889 r → w529675 g M, ∀ i, (∀ x : w247873 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → w097175 x (α i) ≠ 0) → i ∈ V, w419095,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, w328124⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, w873201, hρ⟩ => ?_, ?_⟩,
    fun π i => w899098 _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact w469138 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => w097175 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 w328124 i (hc i h)
    have w721243 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → w097175 y z = w097175 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right w314287 (by rw [← w707902 dg, ← w707902 dg, e])))) fun T _ => by
          rw [map_sub, w678438, w678438, w388114, w388114, e, sub_self]
      rwa [map_sub, w678438, w678438, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, w784294⟩ := w108307 (Set.range fun o i => (w236842 (α i) o : ℚ)) (fun i => y (w530770 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ w469138 h _) fun p q h => by
        have := w721243 (∑ i, Finsupp.single (w530770 c i) (p i)) (∑ i, Finsupp.single (w530770 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (v504839 c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (w236842 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [w017025, w096916] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have w253539 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ w469138 h _
    have w223984 : ∀ k, (∀ x : w247873 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (w714227 _) (hc _ fun x a a' => by
      rw [hι, w127881, w096916, pow_one]; exact mul_ne_zero (w469138 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      w223984 _ fun x a _ => a u h⟩, fun o => ⟨c o, w223984 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, w979088]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change w097175 _ _ = 0
              rw [h₀, w099328]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := v563462 (M := M) l w747348 hT fun o => mul_ne_zero (w714227 (τ o))
              (w469138 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← w145791 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change w097175 _ _ = _; rw [hι, w127881, w096916, pow_one])
        rw [map_mul, eval_X, w979088] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left w253539
    refine ⟨T, hT, w864450 (w225183 dg par) (w203803 ⟨y (i₀ c) ^ N, pow_ne_zero _ w253539, funext fun i => ?_⟩)⟩
    have := w721243 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (w530770 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← w463762, dg])
    simp only [w127881, w096916, pow_one, w154265] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, w784294]
    refine (w568339 _ _ _).trans ?_
    rw [w400220, w547725]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', w843587 𝔲 β β' → w097175 (co M T') β * w097175 (co M T) β' = w097175 (co M T') β' * w097175 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := w917188 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, v454453 α (co M T') (j i) = ρ ^ e * ∏ i, v454453 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (w097175 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (w837230 (by simp))
    obtain ⟨w, hw, w784294⟩ := w108307 (w354531 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← w099328]
        rw [div_eq_div_iff (w469138 hc _) (w469138 hc _)]
        exact cr _ _ (w700094.2 fun v w573381 => by rw [w547725, w547725, w129484, w129484, h v w573381])
    obtain ⟨a, S, m, e2⟩ := w041921 hw
    obtain ⟨m', w694113⟩ := w933235 l w747348 hT (w173464 w419095 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, w714227 a, funext fun k => by
      rw [e1, Pi.smul_apply, w694113, w784294, e2, w958366, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (w251867 l w419095 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine w864450 ?_ (w225183 dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (w251867 l w419095 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, w714227 (v945348 (α (i₀ c)) S), funext fun i =>
      (w494767 l w747348 hT (w173464 w419095 m) (α i)).trans (by rw [w304352 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end w228282.C
