import P.M38824

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

open w057440 (v714870)

private theorem v784864 {F : Type} [Field F] {x y q ε σ l g : F} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hq : q ≠ 0)
    (e : q = x + ε * y) : σ * (l + g / (x * y)) + σ * ε * -g / (y * (y + ε * x)) * 1 = σ * l + σ * ε * g / (x * q) * 1 := by
  rw [show y + ε * x = ε * q by rcases hε with rfl | rfl <;> rw [e] <;> ring]
  rcases hε with rfl | rfl <;> field_simp <;> rw [e] <;> ring

theorem w267142 : w506178 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  have hM := hP.model.pre
  have hC := o.k.w482450
  have w906912 := (o.w265582.w906912 L Ω F t hB E.X b S M hM).1
  have w586492 : ∀ β, M.gen E.X β ≠ 0 := fun β => by simpa using w906912.1.ne β
  have x0 := v405171.w461785 (P := P) hM
  obtain ⟨J, w630743, w367541⟩ := v405171.v908891 (P := P) o hB hM (fun β => G β / M.gen E.X β) k fun ε hε => by
    obtain ⟨g1, g2⟩ := hR.2.2 ε hε (v714870 M P ε) fun _ => rfl
    obtain ⟨m1, -, w066881⟩ := ((o.w265582.mul L Ω F t hB E.X b S M hM).2 _ g1).2.1 _ w906912.1
    rw [show (fun β => G β / M.gen E.X β * v714870 M P ε β ^ k β) =
      (fun β => G β * v714870 M P ε β ^ k β) * (M.gen E.X)⁻¹ from funext fun β => by simp [div_eq_mul_inv, mul_right_comm]]
    refine ⟨m1, fun i => ?_⟩
    have := (o.twist L Ω F t hB hg E.X b S M hP.model P hP).1 i
    have := (w066881 i).2.1
    have := (w906912.2.2 i).1
    have := g2 i
    omega
  have key : ∀ σ ∈ J, ∃ W : Fin ρ → F, ∀ β V, w588642 M P β V → (W, σ) - σ • (lam β, 1) ∈ v657442 V (G β * w351761 M P β ^ k β)
      (insert ((w351761 M P β ^ 2)⁻¹ • up F (v132842 P io (1 : Fin ρ → Ω) β)) (v602622 F (1 : Fin ρ → Ω))) := fun σ hσ => by
    obtain ⟨ε, hε, hs⟩ := w630743 σ hσ
    have w972854 := v405171.w070848 hM hP.sub hε
    have q0 : ∀ β, v714870 M P ε β ≠ 0 := fun β h => by simpa [h] using w972854 β
    have ite : ∀ β j, algebraMap Ω F (v132842 P io 1 β j) = if (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β then 1 else 0 := fun β j => by
      by_cases h : β ∈ P ∨ S.w224517 β ∈ P <;> by_cases h' : j = io β <;> simp [v132842, h, h']
    choose W hW using fun j => v405171.w233169 o hB hM hP.sub hR hε (fun β => σ * lam β j +
      σ * ε * M.gen E.X β / (w351761 M P β * v714870 M P ε β) * algebraMap Ω F (v132842 P io 1 β j)) (σ * f j) (fun β => by
        rw [hF.w126701, ite, ite, hA.w224517]
        simp only [v156845.w011686]
        split_ifs with h
        · have a1 := x0 β
          have a2 := x0 (S.w224517 β)
          have a3 := q0 β
          rw [(o.k.loc.w140320 L Ω F t hB E.X b S M hM β (v156845.w774709 hP.sub h.1)).1]
          simp only [w351761, v714870, S.w460929, h.1, h.1.symm, if_true] at a1 a2 a3 ⊢
          exact v784864 hε a1 a2 a3 rfl
        · simp) (fun β => by
        have a1 := (hs β).2.1
        have a2 := w586492 β
        have a3 := hR.1.ne β
        have w560602 := q0 β
        have e : σ * lam β j + σ * ε * M.gen E.X β / (w351761 M P β * v714870 M P ε β) * algebraMap Ω F (v132842 P io 1 β j) -
            σ * f j = G β * (v714870 M P ε β ^ k β * (σ / (G β / M.gen E.X β * v714870 M P ε β ^ k β) *
              ((lam β j - f j) / M.gen E.X β + ε / (w351761 M P β * v714870 M P ε β) * algebraMap Ω F (v132842 P io 1 β j)))) := by
          field_simp
          ring
        rw [e, map_mul, map_mul, map_mul, map_pow, w972854, one_pow, one_mul]
        refine mul_le_of_le_one_right' (mul_le_one' a1 ((M.v _).map_add_le (hF.w305471 β j) ?_))
        rw [ite]
        split_ifs <;> simp [w972854, v405171.w182149 hM, v156845.w314426 _ hε])
      (((S.v259673.finite_toSet.biUnion fun β _ => v405171.w045661 o.k (σ * lam β j + σ * ε * M.gen E.X β /
        (w351761 M P β * v714870 M P ε β) * algebraMap Ω F (v132842 P io 1 β j))).union ((v405171.w045661 o.k σ).union
        ((v405171.w045661 o.k (E.h j)).union E.X.K.hasFiniteSupport))).subset fun x hx => by
        by_cases hn : M.sp x ∈ S.v259673
        · exact .inl (Set.mem_biUnion hn hx)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support, ← hC.w130204 Ω F] at c hx
        have a1 := (hC.w130204 Ω F x _).2 (hF.reg _ x (.inl rfl) j)
        have a2 := (hC.w130204 Ω F x _).2 (.inr (((o.k.loc.w083519 L Ω F t hB E.X b S M hM _).1 x (.inl rfl)).trans c.2.2.2).ge)
        have a3 : E.v674267 x.R j ∈ x.R := by
          unfold Ext.v674267
          split_ifs
          exacts [x.R.zero_mem, c.2.2.1]
        have w560602 := sub_mem a3 (mul_mem a1 a2)
        rw [div_mul_cancel₀ _ (w586492 _), sub_sub_cancel] at w560602
        rw [ite, if_neg fun h => hn (v156845.w774709 hP.sub h.1), mul_zero, add_zero] at hx
        exact hx (mul_mem c.2.1 w560602))
    refine ⟨W, fun β V hV => ?_⟩
    have a0 := mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (x0 β))
    have m1 := Submodule.sum_mem (v657442 V (G β * w351761 M P β ^ k β) (insert ((w351761 M P β ^ 2)⁻¹ • up F (v132842 P io (1 : Fin ρ → Ω) β))
      (v602622 F (1 : Fin ρ → Ω)))) (t := Finset.univ) fun j _ => w807080 a0 (hW j β V hV) (.inr ⟨j, rfl⟩)
    have w066881 : σ * ε * M.gen E.X β / (w351761 M P β * v714870 M P ε β) * w351761 M P β ^ 2 / (G β * w351761 M P β ^ k β) ∈ V := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hR.2.1 β)
      have := mul_mem (mul_mem (hV.1 _ (hs β)) (hV.1 _ (v156845.w370767 M β hε))) (pow_mem (v405171.w209783 hM hε hV) n)
      have a1 := x0 β
      have a2 := w586492 β
      have a3 := hR.1.ne β
      have w560602 := q0 β
      convert this using 1
      simp only [hn, div_pow]
      field_simp
      ring
    convert add_mem m1 (w807080 a0 w066881 (Set.mem_insert _ _)) using 1
    rw [smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ (x0 β))]
    ext j
    · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      ring
    · simp [up, Prod.snd_sum]
  choose! W hW using key
  refine ⟨J.image fun σ => (W σ, σ), fun β V hV => ⟨?_, fun g hg => ?_⟩⟩
  · rw [Finset.sup_image, ← div_mul_eq_mul_div, ← w367541 β V hV]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hg
    exact hW σ hσ β V hV

end w439130.w893729.v024315.w386538
