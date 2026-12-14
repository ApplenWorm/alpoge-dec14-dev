import P.M24009
import P.M60878
set_option autoImplicit false

open MvPolynomial Set

namespace w258468.w475470
open w258468.w767456 (w098129)
theorem w876644 {L μ ν : Type} [Field L] {C : ℕ} {y : ν → L} {e : μ → ν} (he : Function.Injective e) {x : μ → L} (h : y ∘ e = x) {t : L} (v : w098129 C x t) : w098129 C y t := by
  obtain ⟨Q, ⟨d, c⟩, v⟩ := v
  refine ⟨rename e Q, ⟨(totalDegree_rename_le _ _).trans d, fun β => ?_⟩, by rw [aeval_rename, h, v]⟩
  by_cases z : (rename e Q).coeff β = 0
  · rw [z]
    exact Nat.zero_le _
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e Q β z
    rw [coeff_rename_mapDomain e he]
    exact c u

open w803620 w740347.w196953.J IntermediateField in
theorem w036081 (rel : w258468.w243048) (w413370 : w258468.w989175) (w045350 : w258468.w550765) (w676138 : w803620.w846000) (w840570 : w803620.w931621) (wd : w341306.w618655.w903617) (w791763 : w258468.w943917) : w258468.w897396 := by
  obtain ⟨c₀, h₀, w791763⟩ := w791763
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, w413370⟩ := w413370
  refine ⟨fun σ => 4 * (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1) ^ (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1), (w767456.v387518 h₁ h₂).comp h₀, fun σ => ?_⟩
  obtain ⟨le, w791763⟩ := w791763 σ
  beta_reduce
  generalize c₀ σ = τ at le w791763 ⊢
  have lc : τ ≤ 4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) := by
    have := w767456.v269580 (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) le_rfl
    omega
  refine ⟨le.trans lc, ?_⟩
  intro k _ _ _ L W _ _ _ _ N hN X ξ cut gen w951282 w499190 ne w492572
  obtain ⟨w, top, H⟩ := w791763 k L W N hN X ξ cut gen w951282 w499190 ne
  obtain ⟨j₀⟩ := ne
  have w173738 : ¬ Algebra.IsAlgebraic k W := fun _ => w492572 (eq_bot_of_isAlgClosed_of_isAlgebraic ⊤)
  obtain ⟨n, z, D₀, m, g, w317680, du, m0, hm, w586492, w575353, r1⟩ := w499190
  have nN : n ≤ N := by
    obtain ⟨Y, hY⟩ := w023148.v072991 ξ w951282
    simpa using ((w317680.1.map' j₀.injective).cardinalMk_le_trdeg.trans hY.cardinalMk_eq_trdeg.ge).trans (Cardinal.mk_set_le Y)
  have fg : v021549 k W := w023148.v704198 top
  obtain ⟨Y, hY⟩ := w023148.v072991 w top
  obtain ⟨hn, s, ty⟩ := w767456.v498322 hY w317680
  obtain ⟨D, w357546, -⟩ := (w676138 k W fg (Fin n) _ ty).1
  obtain ⟨w847787, w513829⟩ := (w676138 k W fg (Fin n) z w317680).2 _ D w357546
  replace w513829 := w513829 D₀ ⟨fg, w317680, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have w113447 : ∀ o : Option (Fin n), w161820 D m (fun _ => 1) (o.elim g (fun i => g * z i) * w707046 D z ^ m) := fun o =>
    w767456.w683317 (by cases o; exacts [w575353, r1 _]) w513829
  have w085608 := mul_ne_zero w586492 (pow_ne_zero m w847787)
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨π, li⟩ := (Fin.castLE_injective lc).hasLeftInverse
  refine ⟨n, nN.trans hN, m, hm, Sum.elim (w ∘ π) (w ∘ s), fun o => o.elim g (fun i => g * z i) * w707046 D z ^ m, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := H j
  have w072722 := rel τ k N (hN.trans le) X L ξ a b (cut.imp fun T h => ⟨fun A u => (h.1 A u).trans le, h.2⟩) gen ha hb
  have w277002 : aeval ξ b ≠ 0 := fun e => w492572 (top.symm.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [(_root_.map_eq_zero j).1 ((hw i).trans (by rw [e, div_zero]))]
    exact zero_mem _)))
  have w398963 : ∀ θ ∈ v657442 k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ τ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ w885046 => by
    have sp : ∀ x ∈ v657442 k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      Submodule.mem_comap.1 <| (Submodule.span_le (p := Submodule.comap j.toLinearMap (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)))).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, w160042, dA, eA⟩ := w072722 (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ w885046) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (w767456.v616128 j ty _)
    exact ⟨A, w160042, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := w413370 (τ + c₁ τ) τ (by omega) m (by omega) k W fg (Fin n) _ D w357546 w (range_comp_subset_range _ _) top fun θ w885046 =>
    let ⟨_, w160042, dA, eA⟩ := w398963 θ w885046
    w767456.opt _ _ w160042 (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, -, h1, h2⟩ := w767456.v706521 (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) j (hN.trans le) hn (by omega) 0 ξ a b ha hb w277002 w hw s ty.1
    (fun l => (w398963 _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * w707046 D z ^ m) d0 fun o => (w767456.w455305 w _ _ (hd _ fun O w726233 => by
      rcases o with _ | o
      · have := (w840570 k W fg (Fin n) _ D w357546 O w726233).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (w942054 (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (w017923 _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (w113447 o O w726233).mono (one_le_pow_of_one_le' (w017923 _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have w972854 : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, w098129 C y t → w341306.w618655.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => w972854 (v l), e⟩ : w341306.w618655.w851393 _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, w972854 v, w972854 v'⟩ : w341306.w618655.w787591 _ _ _)
  have he := Function.injective_id.sumMap ((Fin.castLE_injective lc).sumMap (Function.injective_id (α := Fin n)))
    (α := Fin (4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1)))
  have hx : Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim (w ∘ π) (w ∘ s)) ∘ Sum.map id (Sum.map (Fin.castLE lc) id) =
      Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s)) := funext fun i => by
    rcases i with i | i | i
    exacts [rfl, congrArg (fun l => j (w l)) (li i), rfl]
  refine ⟨κ, top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inl (i.castLE lc), congrArg w (li i)⟩))), ty, ?_,
    ⟨Nat.pos_of_ne_zero fun e => w173738 (w317680.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 w085608,
      Sum.forall.2 ⟨fun i => h3 (π i), fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, w972854 (w876644 he hx v), w972854 (w876644 he hx v')⟩⟩,
    fun o p => w045350 k W fg (Fin n) _ D w357546 m _ p (w113447 o)⟩
  convert w317680.1 using 2 with i
  exact (div_eq_iff w085608).2 (show g * z i * w707046 D z ^ m = _ by ring)
end w258468.w475470
