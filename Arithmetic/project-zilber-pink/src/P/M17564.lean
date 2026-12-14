import P.M15545
import P.M98623

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w810138.w557246 w228282.w642562
open w810138.w527224 (v574918 v657442 w977481 w688599 v163401)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334)
variable {g r : ℕ}

lemma w702876 {F Λ : Type} [Field F] (R : Subring F) [IsLocalRing R] {z : F} (z0 : z ≠ 0) (x : Λ → F)
    (key : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧
      (∀ m', V.valuation (x m') ≤ V.valuation (x m)) ∧ V.valuation (x m) ^ D = V.valuation z ^ k)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1)
    (hR : ∀ m (D : ℕ) (k : ℤ), (∀ i, x m ^ D / z ^ k ∈ O i) → x m ^ D / z ^ k ∈ R) :
    ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = x m ^ D := by
  have w569478 : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  choose m D k w109557 top eq using fun i => key (O i) (hO i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have mem : ∀ m', x m' ^ D j / z ^ k j ∈ R := fun m' => hR _ _ _ fun i => by
    have := hj i
    rw [div_le_div_iff₀ (by exact_mod_cast w109557 j) (by exact_mod_cast w109557 i)] at this
    have le : k j * D i ≤ k i * D j := by exact_mod_cast this
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_zpow₀, div_le_one₀ (zpow_pos (w569478 _) _)]
    refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
      ((pow_le_pow_iff_left₀ zero_le' zero_le' (w109557 i).ne').1 ?_)
    rw [pow_right_comm, eq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    exact zpow_le_zpow_right_of_le_one₀ (w569478 _) (hz i).le le
  obtain ⟨V, hV, w613849, hl⟩ := w234834 R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV
  have e1 : (O j).valuation (x m') = (O j).valuation (x (m j)) := le_antisymm (top j m') (w956983 w613849 (top' _))
  have e2 : (O j).valuation (x m') ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_zpow₀] at eq' ⊢
    exact le_antisymm (w956983 w613849 eq'.le) (w956983 w613849 eq'.ge)
  have w694113 : k' * D j = k j * D' := zpow_right_injective₀ (w569478 _) (hz j).ne (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [_root_.zpow_mul, _root_.zpow_mul, ← e2, ← eq, e1, zpow_natCast, zpow_natCast, pow_right_comm])
  have w033666 : V.valuation (x m') ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by
      rw [pow_right_comm, eq', ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, w694113])
  have w574061 : V.valuation (x m' ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, w033666, div_self (zpow_pos (w569478 V) _).ne']
  refine ⟨m', D j, k j, w109557 j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ (zpow_ne_zero _ z0)⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, w574061, inv_one]
  · rw [c, map_zero] at w574061; exact zero_ne_one w574061

theorem w910573 (sys : w055004) (act : w360912) (w905690 : w867174) (H : w250134.w848034) : w167719 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C t T₁ T₂ S X Z T ξ ev N L e G 𝓗 w O D _ hL ok gt w564880 t0 v1 hw mm hO hz w456816 ex
  have h := D.mod
  obtain ⟨κ, w269957, hκ, v2, -, w753680⟩ := w499190 lw.1 v1
  obtain ⟨c, hs⟩ := w905690 g r M m n lw
  obtain ⟨-, hU, fd, -⟩ := hs 𝕃 I c₀ C t S X Z T ξ ev N G L D hL ok
  have w763331 := hL.pos
  have w806244 : w.valuation (((2 * N) ^ X ^ c : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, Nat.cast_ofNat, v2, w753680, one_mul, one_pow]
  have w586492 : (2 * N) ^ X ^ c ≠ 0 := by have := h.pos; positivity
  have w684624 : ∀ {b y : 𝕃}, (2 * N) ^ X ^ c * b * y ∈ w455416 T → ((2 * N) ^ X ^ c : ℕ) * (b * y) ∈ w455416 T := fun hy => by
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  have x : ∀ i, ξ i ∈ w682062 (G.K L T ξ) ev w := fun i => w666944 w753680 (h.hs i).1
  have w274113 : ∀ i, ξ i ∈ G.K L T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, w720778 L a → G.U L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, b, rfl⟩))
  have e2 : ∀ a, w720778 L a → G.U' L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inr ⟨a, b, rfl⟩)
  have w959722 := w828737 h
  have w150603 := w250134.w113124 T 0
  rcases t with ⟨U, c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, st, k, hk⟩ := ex rfl
    refine ⟨γ, st, ⟨k, hk⟩, mm γ st ⟨k, fun y hy => ?_⟩⟩
    have hy' := w384593 hy (w077370 ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) y)
    have a1 := w684624 (hU y hy 0 (.inl rfl)).1
    have a2 := w684624 (hU _ hy' 0 (.inl rfl)).2
    rw [pow_zero, one_mul] at a1 a2
    have w087246 := w239502 w586492 a1
    have w105579 := w239502 w586492 a2
    have w747348 := (gt.2 y hy).1
    have w583709 := (gt.2 _ hy').2
    rw [w250134.v939105 _ (pow_mem w150603 e) w087246, w250134.v855644 _ w150603, mul_right_inj' (pow_ne_zero e t0)] at w747348
    rw [w250134.v939105 _ (pow_mem w150603 e) w105579, w250134.v855644 _ w150603, mul_right_inj' (pow_ne_zero e t0)] at w583709
    have := w320463 (w560129 hO) w456816 (sub_mem (w666944 w806244 a1) (mul_mem (pow_mem (x _) k) (w666944 w806244 a2)))
      (sub_mem (e1 y hy) (mul_mem (pow_mem (w274113 _) k) (e2 _ hy'))) (sub_mem w087246 (mul_mem (pow_mem (w959722 _) k) w105579)) (hk y hy)
    rwa [w250134.v701206 _ w087246 (mul_mem (pow_mem (w959722 _) k) w105579), w250134.v939105 _ (pow_mem (w959722 _) k) w105579,
      w250134.v855644 _ (w959722 _), h.w362701, w747348, w583709] at this
  · obtain ⟨N', s, hs, w110838, hH, hq⟩ := mm
    refine ⟨N', s, hs, w110838, hH, fun a ha => ?_⟩
    obtain ⟨-, a0, -, -, w916375, w512847, hρ, -⟩ := D.ty
    obtain ⟨Q, -, w137746⟩ := D.div
    obtain ⟨⟨-, hT, -, n0, -, rat⟩, ok⟩ := ok
    obtain ⟨root, w419095⟩ := ok L hL
    obtain ⟨S0, w314287⟩ := w962776 sys w763331.ne' hT n0
    have S1 : w943200 (2 * L) (G.ζ L) (G.U' L) := w943200.v663963 G.j G.j.injective (by
      simpa only [root, fun a => (w419095 a).2] using S0)
    have w966260 : w534867 (2 * L) (G.U' L) := fun a => (w314287 a).imp fun m hm c => hm (by rw [← (w419095 _).2, c, map_zero])
    have w982633 : ξ I.z ≠ 0 := fun c => D.ne (by rw [← h.w362701, c, w250134.v767216])
    have w810668 : w720778 L ((4 : ℤ) • a) := ⟨a, ha, fun j => rfl⟩
    have w190959 : ∀ η, w720778 L ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η) := fun η =>
      w384593 w810668 (by rw [map_add, map_smul wt (2 * L : ℤ), w642741, smul_zero, add_zero])
    obtain ⟨o, μ, hμ, w354588⟩ := w983166.1 w810668
    have := w198980 (E := G.K L T ξ) h hw
    have key : ∀ V : ValuationSubring 𝕃, w682062 (G.K L T ξ) ev w ⊓ (G.K L T ξ).toSubring ≤ V.toSubring →
        ∃ (η : v574918 g) (D : ℕ) (k : ℤ), 0 < D ∧ (∀ η', V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η')) ≤
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η))) ∧
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η)) ^ D = V.valuation (ξ I.z) ^ k := fun V hV => by
      obtain ⟨ψ, t⟩ := S1.v401834 V.valuation w966260 (by omega) (w314426 V (ofNat_mem V 2)
        (hV ⟨w666944 (k := 2) (by simpa using v2) (by simpa using one_mem (w455416 T)), (G.K L T ξ).inv_mem (ofNat_mem _ 2)⟩)
        (mul_inv_cancel₀ two_ne_zero))
      have base : ∀ o c, ∃ n : ℤ, ψ ((L : ℤ) • v504839 c + (L : ℤ) • (4 : ℤ) • -w784294 g (w569478 o)) ^ a' (none, c₁) =
          V.valuation (ξ I.z) ^ n := fun o c => by
        obtain ⟨η, hη⟩ := t.ex ((L : ℤ) • v504839 c + (L : ℤ) • (4 : ℤ) • -w784294 g (w569478 o))
        obtain ⟨c', k, w450000, hk⟩ := w965313 sys hT n0 hκ w763331.ne' w269957 o (c + (2 : ℤ) • η)
        have eq : V.valuation (G.U' L ((L : ℤ) • v504839 (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -w784294 g (w569478 o))) =
            V.valuation (ξ (I.u (o, c'))) := w258456 _ w450000 (G.j.injective (by
          rw [map_pow, map_pow, (w419095 _).2, hk, ← w916375]; exact congrArg (· ^ k) (rat _).2.symm))
        rw [show (L : ℤ) • v504839 c + (L : ℤ) • (4 : ℤ) • -w784294 g (w569478 o) + (2 * L : ℤ) • v504839 η =
          (L : ℤ) • v504839 (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -w784294 g (w569478 o) by (try simp only [w846032, w995970, w246916, w099160, w009283]) <;> module, eq] at hη
        have nz : (o, c') ∉ Z' := fun m => t.ne _ (by rw [← hη, w512847 _ m, map_zero])
        refine ⟨a' (o, c'), ?_⟩
        rw [← hη, ← map_pow, (hρ _ nz).1, map_mul, map_pow,
          w314426 V (hV ⟨x _, w274113 _⟩) (hV ⟨x _, w274113 _⟩) (hρ _ nz).2, mul_one, zpow_natCast]
      obtain ⟨D', w109557, hD⟩ := t.v814383 (by exact_mod_cast hL) (by omega) ((4 : ℤ) • -w784294 g (w569478 o))
        ((Valuation.ne_zero_iff _).2 w982633) _ fun c => ⟨by
          simpa only [w019990, neg_zero, smul_zero, add_zero] using base none c, base o c⟩
      obtain ⟨k, hk⟩ := hD (pp ((4 : ℤ) • a)) (-μ) (by rwa [abs_neg])
      rw [t.congr (b := (4 : ℤ) • a)
        (by simp only [map_add, map_smul, map_neg, w542247, w711674, neg_zero, smul_zero, add_zero])
        (by rw [w354588]; simp only [map_add, map_smul, map_neg, w642741, w832776]; module)] at hk
      obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • a)
      exact ⟨η, _, k, Nat.mul_pos w109557 a0, fun η' => (t.le _ η').trans hη.ge, by rw [hη, hk]⟩
    let ι := {φ : G.K L T ξ →ₐ[v436134 T] 𝕃 // ∃ σ : 𝕃 ≃ₐ[v436134 T] 𝕃, v163401 (G.K L T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      w688599 T (G.K L T ξ) ev w (w527224.v132842 O σ)}
    choose σ s1 s2 w624511 using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, w456816⟩⟩
    obtain ⟨η, D', k, w109557, f, f1, f2, w085608, w160708⟩ := w702876 _ w982633 _ key (fun i : ι => w527224.v132842 O (σ i))
      (fun i => le_trans inf_le_left (w710808 (w548573 hO _) (w624511 i))) (fun i => (w559312 O _ _).2 (s2 i)) fun η D k hi => by
        have w864189 := (G.K L T ξ).div_mem (pow_mem (e2 _ (w190959 η)) D) (zpow_mem (w274113 I.z) k)
        have u1 : T 0 ^ X ^ c * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η) ∈ w682062 (G.K L T ξ) ev w :=
          w666944 w806244 (w684624 (hU _ (w190959 η) _ (.inr le_rfl)).2)
        obtain ⟨j, hj⟩ : ∃ j : ℕ, T 0 ^ j / ξ I.z ^ k ∈ w682062 (G.K L T ξ) ev w := by
          obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · refine ⟨j, ?_⟩
            rw [zpow_natCast, ← div_pow, div_eq_of_eq_mul w982633 (w137746.trans (mul_comm _ _))]
            exact pow_mem (w250134.w713358 _ x Q) j
          · refine ⟨0, ?_⟩
            rw [_root_.zpow_neg, zpow_natCast, pow_zero, div_inv_eq_mul, one_mul]; exact pow_mem (x _) j
        refine ⟨w029969 H h hw hO w864189 (k := X ^ c * D + j) ?_ fun ρ t => ?_, w864189⟩
        · have := mul_mem (pow_mem u1 D) hj
          rw [mul_pow, ← pow_mul] at this
          rw [pow_add]; convert this using 1; ring
        · have le := w710808 (w548573 hO ρ) t
          rcases (((w527224.v132842 O ρ).valuation_le_one_iff _).2 (le (x I.z))).eq_or_lt with c | c
          · obtain ⟨η', D', k', D1, top, eq⟩ := key _ (le_trans inf_le_left le)
            rw [c, _root_.one_zpow, pow_eq_one_iff_of_nonneg zero_le' D1.ne'] at eq
            refine ((w527224.v132842 O ρ).valuation_le_one_iff _).1 ?_
            rw [map_div₀, map_zpow₀, c, _root_.one_zpow, div_one, map_pow]
            exact pow_le_one' ((top η).trans eq.le) D
          · have c' := (w559312 O _ _).1 c
            have e := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c', t⟩) ⟨_, w864189⟩
            exact (congrArg (· ∈ O) e).mp (hi ⟨_, ρ, rfl, c', t⟩)
    have le := w710808 (w560129 hO) w456816
    refine ⟨η, D', k, ⟨w109557, ?_⟩, hq a η D' k ha ⟨w109557, ?_⟩⟩
    · rw [← map_pow, ← w160708, map_mul, map_zpow₀, w314426 O (le f1.1) (le f2.1) (mul_inv_cancel₀ w085608), one_mul]
    · obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, k = i - j := ⟨k.toNat, (-k).toNat, (Int.toNat_sub_toNat_neg k).symm⟩
      have w255117 := mul_mem (pow_mem (w564880 _ (w190959 η)).2 D') (pow_mem (w959722 I.z) j)
      have w875734 := mul_mem (pow_mem (pow_mem w150603 e) D') (pow_mem (w959722 I.z) i)
      have e' : f * ((T 0 ^ e) ^ D' * ξ I.z ^ i) =
          (T 0 ^ e * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η)) ^ D' * ξ I.z ^ j := by
        rw [mul_pow, ← w160708, zpow_sub₀ w982633, zpow_natCast, zpow_natCast]; field_simp
      have := le_antisymm (w297981 h hw f1.1 w255117 w875734 e') (w297981 h hw f2.1 w875734 w255117 (by rw [← e', inv_mul_cancel_left₀ w085608]))
      rw [w250134.v939105 _ (pow_mem (w564880 _ (w190959 η)).2 D') (pow_mem (w959722 I.z) j),
        w250134.v939105 _ (pow_mem (pow_mem w150603 e) D') (pow_mem (w959722 I.z) i), w250134.v855644 _ (w564880 _ (w190959 η)).2,
        w250134.v855644 _ (pow_mem w150603 e), w250134.v855644 _ w150603, w250134.v855644 _ (w959722 _), w250134.v855644 _ (w959722 _), h.w362701,
        (gt.2 _ (w190959 η)).2, mul_pow, mul_assoc, map_mul, map_mul w.valuation (_ ^ D') (_ ^ i),
        mul_right_inj' ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ (pow_ne_zero _ t0))), map_mul, map_pow, map_pow,
        map_pow] at this
      have s0 := (Valuation.ne_zero_iff w.valuation).2 D.ne
      rw [zpow_sub₀ s0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ s0), this]

end w228282.w557246
