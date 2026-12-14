import P.M99828

namespace w595962

open w242173.K w217432 v790910 w239205.T w123946 w892023 w357067 w357067.w664428 Matrix Module

open Polynomial IntermediateField in
private theorem w360389 (F : w870640) [NumberField F] :
    ∃ (L : w870640) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧ finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ w340002)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet w340002)) (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ w340002)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet w340002), {}, .of_separable_splitting_field sep, ?_, ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2 (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ w340002)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {g k N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ w632472 A e}

theorem w097010 (t : w062698 A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l, j (k • w502884 l) = 0) (N₀ : N ≠ 0) (w376869 : 8 ∣ N) :
    ∃ (L : w870640) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a', IsRat a →
        w391106 A hσ (j a) = j a' → ∃ t : ℂ, σ ∘ v779970 N Ω ((N : ℝ) • a) = t • v779970 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, π, w774495, rfl, hπ⟩ := w954979 t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := w209888.w115726 w123946.v490912 A T₀
  obtain ⟨L₁, _, le₁, w273849, w816915⟩ := w814108.w235671
    (DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)) fin (w123946.v490912 _ A _ T₀).2.le (w209888.w962414 fin)
  obtain ⟨L₂, _, le₂, root, w468718, -⟩ := w814108.w512005 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← w368857,
      w561525.w001669 (t := 0) 1 (by push_cast; ring), w561525.w287139]))
  obtain ⟨L, _, _, w514597, w982306⟩ := w360389 L₂
  rw [t.dim] at w273849
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans w514597), w982306.trans (Nat.factorial_le
    (w468718.trans (Nat.mul_le_mul_right _ w273849))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := w488465 e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (w514597 m)))
  have inj := v790910.w350878 A (i := algebraMap K w340002) e rfl
  have act (Q : v790910.w207321 A) : w391106 A hσ (v790910.w300491.map A e rfl Q) = v790910.w300491.map A e rfl (γ • Q) :=
    (w409063.w462507 rfl _ _ (w509223 hσ) Q).trans (w409063.w462507 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : v790910.w207321 A) (h : n • Q = 0) : γ • Q = Q :=
    (w816915 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ w123946.w829584 _) : π (k • a) = 0 := inj ((w118873.1 (w959501.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, w457948, law⟩ := (w774495.v482476 k₀ zero).v008408
  obtain ⟨a, rfl⟩ := w663529.w831424 r
  obtain ⟨n, n₀, q⟩ := w663529.w876982 a
  obtain ⟨U, ⟨-, u₁⟩, w188269⟩ := law γ (w774495.w384715 k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((w376869.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace w188269 : ∀ a, (4 * N ^ 2 * n) • a ∈ w123946.w829584 _ → γ • π a = π (U a) := fun a h => w188269 a h ()
  have w178655 := X.w691979.w178655 2 le_rfl
  have up {m n : ℕ} {a : w811617 (Fin g)} (d : m ∣ n) (h : m • a ∈ w123946.w829584 _) : n • a ∈ w123946.w829584 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ w123946.w829584 _) : U a - a ∈ w123946.w829584 _ := w774495.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← w188269 a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (w335630 w457948 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) : v821038 m X.Ω (v382633 a) b = c * e (w972854 m ε θ a b) := by
    rw [← w407663.w689758, w123946.w972854, w123946.w972854, map_mul, w457948.ex, w457948.w456816, mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) : σ (v821038 N X.Ω (v382633 a) b) = σ c / c * v821038 N X.Ω (v382633 (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ := w286834 w178655 N₀ (fun x h => one x (up ⟨2, by ring⟩ h)) (w938414.w454351 N₀ b)
    have w477336 := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (w938414.w454351 N₀ b)
    have w342685 : (4 * N ^ 2 * n) • N • a ∈ w123946.w829584 _ := by rw [smul_comm]; exact nsmul_mem q N
    have w855738 := (w603196 s one_ne_zero).w443008 (N • U a + w837989 b) y y₁
    beta_reduce at w855738
    rw [w457948.w456816, w457948.w456816, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at w855738
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, w972854, w972854, map_mul γ.1,
      (u₁ _ w477336).2 _ w342685, (u₁ _ (by rw [smul_add]; exact add_mem w342685 w477336)).1, map_add, map_nsmul, y₂, ← add_assoc, w855738,
      ← mul_assoc, ← w178655.add, ← mul_one (ε (w419095 (w837989 b) _)), ← y₃, ← w178655.add]
    congr 4
    simp only [w419095, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := w118873.1 (t.ker.1 (show j (v382633 (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, w188269 a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.w520184 (even_iff_two_dvd.2 (.trans (by decide) w376869))] at key
  refine ⟨σ c / c * ex (N ^ 2 * sym a' (w502884 l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, w791820 s, w791820 s, smul_eq_mul, mul_assoc]
  exact key b

end w595962
