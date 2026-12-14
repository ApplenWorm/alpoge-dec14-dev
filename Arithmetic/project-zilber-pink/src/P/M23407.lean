import P.M62076
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w581521.w527224.w408519
open IntermediateField IsUltrametricDist
noncomputable section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {K : Subfield C} {p : ℕ} [hp : Fact p.Prime] [IsAlgClosed C] [CharZero C]

open Classical in
theorem v072991 (lt : ‖(p : C)‖ < 1) (hK : ∀ a ∈ K, (‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) ∧ (‖a‖ ≤ 1 → ∃ c ∈ K, ‖a - c ^ p‖ < 1))
    (iso : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ‖σ a‖ = ‖a‖) {N : Subgroup (w997872 K)} (h : N ∈ v522024 K) :
    ∃ (n : ℕ) (x y : Fin n → C) (α : C), (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) →
      w ∈ algebraicClosure K C ∧ (∀ g ∈ N ⊓ (v157470 K p).ker, g.1 w = w) ∧ ‖w‖ ≤ p) ∧
      (∀ h ∈ (v157470 K p).ker, ∑ i, x i * h.1 (y i) = if h ∈ N then 1 else 0) ∧
      ∑ᶠ c : (v157470 K p).ker ⧸ N.subgroupOf (v157470 K p).ker, c.out.1.1 α = 1 := by
  obtain ⟨n1, w570428, -⟩ := w123564 h
  obtain ⟨b, w747348, w583709, w462446⟩ := h
  have ker := w493803 (K := K) (p := p)
  have w292208 : (v157470 K p).ker.Normal := inferInstance
  generalize (v157470 K p).ker = H at *
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card (H ⧸ N.subgroupOf H) = d + 1 := Nat.exists_eq_add_one_of_ne_zero Fintype.card_ne_zero
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  obtain ⟨r, w575353, r1, r2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ d := by
    have a := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1) (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)⁻¹)
    exact ⟨_, by positivity, a, (Real.rpow_inv_natCast_pow (by positivity) d.succ_ne_zero).symm.trans_le
      (pow_le_pow_of_le_one (by positivity) a.le d.le_succ)⟩
  obtain ⟨y, w253539, w223984, y2⟩ := w301269 (NormedField.toAbsoluteValue C) K b r hp.1 norm_add_le_max lt hK iso w747348 r1
  obtain ⟨F, hF⟩ : ∃ F : Subfield C, ∀ w, w ∈ F ↔ w ∈ algebraicClosure K C ∧ ∀ g ∈ N ⊓ H, g.1 w = w :=
    ⟨(algebraicClosure K C).toSubfield ⊓ ⨅ g ∈ N ⊓ H, RingHom.eqLocusField (g.1 : C →+* C) (RingHom.id C), fun w => by
      simp only [Subfield.mem_inf, Subfield.mem_iInf]; rfl⟩
  have w616670 : y ∈ F := Subfield.closure_le.2 (by
    rintro a ((e | e) | ⟨j, e⟩)
    exacts [(hF a).2 ⟨IntermediateField.algebraMap_mem _ (⟨a, e⟩ : K), fun g _ => g.2.2 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (w747348 a e), fun g hg => (w462446 g).1 hg.1 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (w933625 e), fun g hg => (ker g).1 hg.2 a j e⟩]) w253539
  obtain ⟨Y, hY⟩ : ∃ Y : H ⧸ N.subgroupOf H → C, ∀ h : H, Y h = h.1.1 y := ⟨fun c => c.out.1.1 y, fun h => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) h
    beta_reduce
    rw [e]
    exact congrArg h.1.1 (((hF y).1 w616670).2 n.1.1 ⟨n.2, n.1.2⟩)⟩
  have w590009 : Y 1 = y := hY 1
  have act : ∀ (h : H) c, h.1.1 (Y c) = Y (h * c) := fun h c => QuotientGroup.induction_on c fun g => by
    rw [← QuotientGroup.mk_mul, hY, hY]; rfl
  have w079901 : ∀ c c' : H ⧸ N.subgroupOf H, c.out.1.1 (Y c') = Y (c * c') := fun c c' => by rw [act, QuotientGroup.out_eq']
  have sep : ∀ c, c ≠ 1 → r < ‖y - Y c‖ := fun c => QuotientGroup.induction_on c fun g c => by
    rw [hY, norm_sub_rev]
    refine y2 g.1.1 g.1.2.2 ((ker _).1 g.2) (by_contra fun e => c ((QuotientGroup.eq_one_iff g).2 ((w462446 _).2 fun a ha => ?_)))
    exact by_contra fun n => e ⟨a, ha, n⟩
  have inj : Function.Injective Y := fun c c' e => inv_mul_eq_one.1 (by_contra fun n => (sep _ n).not_ge (by
    rw [← w079901, ← e, w079901, inv_mul_cancel, w590009, sub_self, norm_zero]; exact w575353))
  let T := F.toSubring ⊓ v129527 C
  have YT : ∀ c, Y c ∈ T := fun c => QuotientGroup.induction_on c fun g => by
    rw [hY]
    exact ⟨(hF _).2 ⟨mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 ((hF y).1 w616670).1).algHom (w997872.v784864 g.1).toAlgHom),
      fun n hn => g.1.1.symm_apply_eq.1 (((hF y).1 w616670).2 (g.1⁻¹ * n * g.1) ⟨n1.conj_mem' _ hn.1 _, w292208.conj_mem' _ hn.2 _⟩)⟩,
      (g.1.2.1 y).trans_le w223984⟩
  have cd : (Finset.univ.erase (1 : H ⧸ N.subgroupOf H)).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]; rfl
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ c ∈ Finset.univ.erase 1, (y - Y c) := ⟨_, rfl⟩
  have D1 : (p : ℝ)⁻¹ ≤ ‖D‖ := r2.trans (by
    rw [hD, norm_prod, ← cd, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => w575353) fun c hc => (sep c (Finset.ne_of_mem_erase hc)).le)
  have w109557 : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) D1
  have w269440 : ∀ w ∈ T, w / D ∈ F ∧ ‖w / D‖ ≤ p := fun w hw => ⟨div_mem hw.1 (hD ▸ prod_mem fun c _ => sub_mem w616670 (YT c).1), by
    rw [norm_div, div_le_iff₀ w109557]
    exact le_trans hw.2 ((inv_le_iff_one_le_mul₀' (by positivity)).1 D1)⟩
  have w915658 : y ∈ T := ⟨w616670, w223984⟩
  refine ⟨d + 1, fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i / D, fun i => y ^ i.1, y ^ d / D, fun w hw => ?_,
    fun h hh => ?_, ?_⟩
  · rw [← and_assoc, ← hF]
    obtain rfl | ⟨i, rfl | rfl⟩ := hw
    · exact w269440 _ (pow_mem w915658 d)
    · refine w269440 _ ?_
      rw [show Lagrange.nodal (Finset.univ.erase 1) Y = (Lagrange.nodal (Finset.univ.erase 1) fun c => (⟨Y c, YT c⟩ : T)).map
        T.subtype by simp [Lagrange.nodal, Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · exact ⟨pow_mem w616670 _, (v049081 w223984 _).trans p1.le⟩
  · simp only [map_pow, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i * h.1 y ^ i,
      ← Polynomial.eval_eq_sum_range' (by rw [Lagrange.natDegree_nodal, cd]; exact d.lt_succ_self)]
    split_ifs with c
    · rw [((hF y).1 w616670).2 h ⟨c, hh⟩, Lagrange.eval_nodal, ← hD, div_self (norm_pos_iff.1 w109557)]
    · rw [← hY ⟨h, hh⟩, Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨mt (QuotientGroup.eq_one_iff (N := N.subgroupOf H) ⟨h, hh⟩).1 c,
        Finset.mem_univ _⟩), zero_div]
  · have := Lagrange.coeff_eq_sum (s := Finset.univ) inj.injOn (P := Polynomial.X ^ d) (by
      rw [Polynomial.degree_X_pow, Finset.card_univ, hd]; exact_mod_cast d.lt_succ_self)
    rw [Finset.card_univ, hd, Nat.add_sub_cancel, Polynomial.coeff_X_pow_self] at this
    rw [finsum_eq_sum_of_fintype, this]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD, ← w590009, map_div₀, map_pow, map_prod, w079901, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg _ (Finset.prod_equiv (Equiv.mulLeft c) (fun i => by simp) fun i _ => by rw [map_sub, w079901, w079901, mul_one]; rfl)

end
end w581521.w527224.w408519
