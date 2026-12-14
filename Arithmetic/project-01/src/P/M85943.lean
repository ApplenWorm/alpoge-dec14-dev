import P.M18148
import P.M68066
import P.M69144

set_option autoImplicit false
open MvPolynomial w341306
namespace w675311

theorem w082450.v563462 {σ : v088177} {k A J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p j : ℕ} (ϑ : v512374 σ J')
    (δ : Fin p → Derivation k A A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) (φ : A →ₐ[k] ℂ) (v : Fin j → Fin p → ℂ) (c : ℂ) :
    ‖w737743 ϑ δ G' P φ fun i => c • v i‖ = ‖c‖ ^ j * ‖w737743 ϑ δ G' P φ v‖ := by
  have e : ∀ w, v680926 δ G' φ (c • w) = c • v680926 δ G' φ w := fun w => by
    simp only [v680926, Finset.smul_sum, Pi.smul_apply, smul_assoc]
  simp only [w737743, e]
  rw [MultilinearMap.map_smul_univ _ fun _ => c, Finset.prod_const, Finset.card_fin, norm_smul, norm_pow]

theorem w998928 : v119115 → w605869 → w742713 → w727392 → w191989 := by
  intro o w302158 sl co s N n d u u' e
  obtain ⟨B₂, e₂, w277002, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (o.w553143 s N d).1
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν F G' P g st mu w002935
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, w971503, hs⟩ := w302158 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ w588463 w873201 hc => ?_⟩
  have w669257 : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ w669257 fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear w669257
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have w107538 := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A (v167553 s N d) J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ w002935
  have w207706 := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have w070244 : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), v858917 ϑ (fun w => w910061 (Φ w : A →+* ℂ) G') (fun w => P.w910061 (Φ w : A →+* ℂ)) w v =
      w737743 ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => w207706 p δ (v i) w (v i) fun x => w107538 x _)
  have mu' := ((o.w547636 s N A F).2.2.2.1 d mu).1 g.val
  have cn := fun y => w311857.v990159 (Φ y : A →+* ℂ) g (((o.w553143 s N d).2 A F mu).2.1 g)
  generalize w547636 g.val F = F' at *
  have w399601 := (o.w547636 s N A F').2.2.2.2.2.1 ℂ (Φ w : A →+* ℂ)
  have eg : w910061 (Φ w : A →+* ℂ) (w553143 d F') = w553143 d (map (Φ w : A →+* ℂ) F') :=
    _root_.funext fun j => MvPolynomial.ext _ _ fun α => by simp [w910061, coeff_map, hε]
  have cf : ∀ (v : Fin p → ℂ) j α, (v680926 δ (w553143 d F') (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i (F'.coeff (ε j α))) :=
    fun v j α => by simp [v680926, w910061, coeff_sum, coeff_map, hε, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have w354928 : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 w873201).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun y => g.val.map (Φ y : A →+* ℂ)) f1
    (fun i j => sh.2.1 (g.val i j)) (fun y _ => ⟨w311857.v409239 _ g, cn y⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (w080660 F' (e.φ t))‖ / (B₂ * R ^ e₂)) w588463 (by positivity) (fun b α => ⟨by
      rw [w910061, coeff_map, hε]
      exact (hc _).1, fun i => by
      refine (congrArg (fun G : v167553 s N d → w704041 N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => w107538 x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, w354928]
      exact (inv_mul_le_one₀ w873201).2 ((hc _).2 i)⟩) fun x hx x1 => by
      simp only [eg] at hx ⊢
      obtain ⟨ι, κ, h⟩ := ha t _ R (w399601.2.2.2.2 d mu') w588463 (fun α => by rw [coeff_map]; exact (hc α).1) x hx x1
      rw [w399601.2.2.2.1] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [w070244, w070244, w082450.v563462, w354928] at h
  refine (w801605.v796793 p0 w873201 h).trans (le_of_eq ?_)
  congr 2
  ring

end w675311
