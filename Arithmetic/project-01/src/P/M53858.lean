import P.M99403
import P.M21621
set_option autoImplicit false

noncomputable section
open MvPolynomial Finset
namespace w341306.w618655

theorem w012389.w361913 (n d : ℕ) : ((univ : Finset (Fin n)).finsuppAntidiag d).card ≤ (d + 1) ^ n := by
  have := card_le_card_of_injOn (s := (univ : Finset (Fin n)).finsuppAntidiag d) (t := Fintype.piFinset fun _ : Fin n => range (d + 1)) (fun β => (β : Fin n → ℕ))
    (fun β m => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le
      ((single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (mem_finsuppAntidiag.1 (mem_coe.1 m)).1)))) fun _ _ _ _ e => Finsupp.ext (congrFun e)
  simpa using this

theorem w677044 : w087046 → w711768 → w531029 := by
  intro w292559 w582664
  have w857491 : Primrec fun σ : ℕ => (σ + 1) ^ σ := ((w292559 _ _).1 Primrec.succ Primrec.id).2.2.1
  refine ⟨fun σ => σ * (σ + 1) ^ σ * σ + (σ + 1) ^ σ * (σ + 1) ^ σ + 1, (((w292559 _ _).1 ((w292559 _ _).1 ((w292559 _ _).1 ((w292559 _ _).1 Primrec.id w857491).2.1 Primrec.id).2.1 ((w292559 _ _).1 w857491 w857491).2.1).1
    (Primrec.const 1)).1).to_comp, fun σ n hn d hd F H hF H1 => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ((univ : Finset (Fin n)).finsuppAntidiag d).card := ⟨_, rfl⟩
  have p : ∀ a ≤ σ + 1, ∀ b ≤ σ, a ^ b ≤ (σ + 1) ^ σ := fun a u b w => (Nat.pow_le_pow_left u b).trans (Nat.pow_le_pow_right σ.succ_pos w)
  have m := (hM.trans_le (w012389.w361913 n d)).trans (p _ (Nat.succ_le_succ hd) n hn)
  have c1 := Nat.mul_le_mul (Nat.mul_le_mul hn m) hd
  have c2 := Nat.mul_le_mul m (p n (hn.trans σ.le_succ) d hd)
  refine ⟨fun g d3 r r' i j => ?_, fun g B b w971503 hg α => (w341306.v206540.v121055 hF b (by linarith) hg α).trans ?_⟩
  · have one : ∀ (g : GL (Fin n) ℂ) (G : w341306.w704041 n) (μ : ℝ), G.IsHomogeneous d → w341306.v559251 d H G → w341306.v559251 d H (w341306.subst g⁻¹.val G) → (∀ i j, ‖g⁻¹.val i j‖ ≤ μ) →
        ∀ i j, ‖g.val i j‖ ^ (d - 1) ≤ (n * M * d : ℕ) * H ^ 2 * μ := fun g G μ h p q m i j => by
      have := w341306.v206540.v345744 h p.1 q.2 (y := g.val.mulVec (Pi.single j 1)) m j (fun l => by
        rw [(w582664 n ℂ G).2.2.2.2.2.2.2.1, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]) i
      rw [Matrix.mulVec_single_one, ← hM] at this
      exact this
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨⟨s, p, q⟩, w382937⟩ := Finite.exists_max fun z : Bool × Fin n × Fin n => ‖(bif z.1 then g else g⁻¹).val z.2.1 z.2.2‖
    refine (w382937 (true, i, j)).trans (w341306.v206540.fin (K := (n * M * d : ℕ)) d3 ?_ H1 (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (Nat.cast_le.2 (c1.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _)))))
    cases s
    · exact one g⁻¹ F _ hF r r' (fun a b => w382937 (true, a, b)) p q
    · exact one g _ _ ((w582664 n ℂ F).2.2.1 _ d hF) r' (by rwa [(w582664 n ℂ F).2.1, Units.mul_inv, (w582664 n ℂ F).1]) (fun a b => w382937 (false, a, b)) p q
  · rw [← hM, mul_pow, mul_assoc _ H, show (M : ℝ) * (n ^ d * B ^ d * H) = (M * n ^ d : ℕ) * (H * B ^ d) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (c2.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _)))) (by positivity)

end w341306.w618655
