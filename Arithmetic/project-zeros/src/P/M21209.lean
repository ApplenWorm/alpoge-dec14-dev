module

public import P.M65327
public import P.M23067
public import P.M00916
public import P.M63204
public import P.M16091
public import P.M05341
public import P.M60352
public import P.M03469
public import P.M95525
public import P.M97216
public import P.M48610

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w418820

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w822904 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → w189047} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ w413510 S₁ w480636 s : ℝ} (θ : ℝ≥0) (u : w889322 w (∀ α, ZMod (q α))),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).v364617 m k₀ k₁) → (∀ α, (P' α).v364617 m k₀ k₁) → (∀ α, (P α).v364617 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.w514595 sc (q α) (w858600 h η K α),
      w623087 u (w889322.v361912 fun α => (J α).tow223076.tow889322) (ε * Real.sqrt (Fintype.card σ))) →
    v542217 u R D o → w648824.w974681 sc (w858600 h η K) u lo U δ →
    (∀ ζ : ∀ α, w551197 w sc (q₁ α) (w858600 h η P' α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 u (w889322.v361912 fun α => (ζ α).tow889322) (δ₁ * Real.sqrt (Fintype.card σ))) →
    v974137 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    w142918 w413510 S₁ w480636 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ w413510 / 10 ^ 9 →
    (∀ w748354 : ∀ i, w551197 w sc (q₃ i) (w858600 h η P i), (∀ i, w648824.w464626 (w748354 i)) →
        Le w589130 (w648824.w406929 θ qx u) (w889322.v361912 fun i => (w748354 i).tow889322)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * w001460 ((sc.T ^ 9)⁻¹) S +
              w648824.v670591 sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨cc, hcc⟩ := w648824.w504714
  refine ⟨max cc 4, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _
    R D o ε δ δ₁ S Λ e₀ w413510 S₁ w480636 s θ u
    hT _ hsup _ w276977 w348334 hθ₀ hθ _ w503590 w401600 hU hlo _ w922698 w908310 w100591 w255491 hq₁ w396377 w767755 w339513
    _ _ _ _ _ hle w245098 w641307 w287835 _ _ _ _ _ _ w748354 w319721
  have w318966 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w180663 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w143865 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hn : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have w148024 : 4 ≤ c := le_trans (le_max_right _ _) hc
  have w368661 : cc ≤ c := le_trans (le_max_left _ _) hc
  obtain ⟨Q₀, Q₂, w958609, w454998, w711714, w453254, w101152, w834371⟩ := w467688 w318966 q hlo w908310
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(w958609 α).ne'⟩
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(w454998 α).ne'⟩
  have w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (w101152 α).2.trans hU
  have w435889 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (w834371 α).2.trans hU
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => by exact_mod_cast NeZero.pos r
  have w930563 : ∀ {x y : ℝ}, 0 ≤ x → x * sc.T ^ 10 ≤ y → x ≤ y := fun hx hxy =>
    le_trans (le_mul_of_one_le_right hx w957931) hxy
  have w181936 : ∀ α, (q₁ α : ℝ) ≤ q α := fun α => w930563 (hpos _).le (hq₁ α)
  have w371934 : ∀ α, (q₁' α : ℝ) ≤ q₁ α := fun α => w930563 (hpos _).le (w767755 α)
  have w552110 : ∀ α, (q₃ α : ℝ) ≤ q₁' α := fun α =>
    le_trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ w857782)) (w339513 α)
  have w432717 : ∀ α, (q α : ℝ) ≤ Q₀ α := fun α => by exact_mod_cast w711714 α
  have w052584 : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hq₁ α).trans (w432717 α)
  have w660092 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α =>
    (mul_le_mul_of_nonneg_right (w371934 α) (by positivity)).trans (w052584 α)
  have w556867 : ∀ α, (q₁' α : ℝ) * sc.T ^ 4 ≤ q₁ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (hpos _).le) (w767755 α)
  have w977939 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w908310 α]
  have w981730 : ∀ α, zc ≤ Real.log (q₁' α) := fun α =>
    (w100591 α).trans (Real.log_le_log (hpos _) (w552110 α))
  have w879853 : ∀ α, Real.log (q₁' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) ((w371934 α).trans (w181936 α))).trans (w977939 α)
  have w378185 : ∀ α, zc ≤ Real.log (q₁ α) := fun α =>
    (w981730 α).trans (Real.log_le_log (hpos _) (w371934 α))
  have w063902 : ∀ α, Real.log (q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) (w181936 α)).trans (w977939 α)
  have w925744 : ∀ (g : ℝ≥0 → ℝ≥0), g 0 = 0 → Monotone g → (∀ x, x ≤ 1 → g x ≤ 1) → ∀ α,
      (∀ (r : ℕ) [NeZero r], lo ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        Nonempty (w.w514595 sc r fun j μ => g (w858600 h η P' α j μ))) ∧
      ∀ (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        ∃ ζ : w551197 w sc r (fun j μ => g (w858600 h η P' α j μ)), w648824.w464626 ζ := by
    intro g hg0 hgm hg1 α
    have := hsup _ (w514791 (w276977 α) g hg0 hgm hg1)
    rw [w278051 _ h η g hg0] at this
    exact this
  have w049990 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      (∃ ζ : w551197 w sc r f, w648824.w464626 ζ) → ∃ ζ : w551197 w sc r g, w648824.w464626 ζ := by
    rintro r _ f g rfl hf
    exact hf
  have w248707 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      Nonempty (w.w514595 sc r f) → Nonempty (w.w514595 sc r g) := by
    rintro r _ f g rfl hf
    exact hf
  have w755921 : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → (1 / 2 : ℝ≥0) * (x + y) ≤ 1 := fun x y hx hy =>
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) zero_le).trans (by norm_num)
  have w943200 := w925744 (fun x => min x θ) (by simp) (fun a b hab => min_le_min_right θ hab)
    (fun x hx => (min_le_left _ _).trans hx)
  have w413510 := w925744 (fun x => x - θ) (by simp) (fun a b hab => tsub_le_tsub_right hab θ)
    (fun x hx => tsub_le_self.trans hx)
  have S0 := w925744 (fun x => (1 / 2 : ℝ≥0) * x) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left hab zero_le)
    (fun x hx => by simpa using w755921 x 0 hx zero_le_one)
  have S1 := w925744 (fun x => (1 / 2 : ℝ≥0) * (x + min x θ)) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (min_le_min_right θ hab)) zero_le)
    (fun x hx => w755921 x _ hx ((min_le_left _ _).trans hx))
  have w649985 := w925744 (fun x => (1 / 2 : ℝ≥0) * (x + (x - θ))) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (tsub_le_tsub_right hab θ)) zero_le)
    (fun x hx => w755921 x _ hx (tsub_le_self.trans hx))
  have w979414 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * w858600 h η P' α j μ) = (1 / 2 : ℝ≥0) • w858600 h η P' α :=
    fun α => by funext j μ; simp
  have heq1 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * (w858600 h η P' α j μ + min (w858600 h η P' α j μ) θ)) =
      (1 / 2 : ℝ≥0) • (w858600 h η P' α + fun m μ => min (w858600 h η P' α m μ) θ) :=
    fun α => by funext j μ; simp
  have heq2 : ∀ α, (fun j μ => (1 / 2 : ℝ≥0) * (w858600 h η P' α j μ + (w858600 h η P' α j μ - θ))) =
      (1 / 2 : ℝ≥0) • (w858600 h η P' α + fun m μ => w858600 h η P' α m μ - θ) :=
    fun α => by funext j μ; simp
  have w702786 : ∀ α, w858600 h η P α = fun j μ => w858600 h η P' α j μ - θ := fun α => by
    have w462405 : P α = fun j k => P' α j k - θ := by funext j k; exact (w503590 α j k).symm
    simp only [w858600]
    rw [w462405, w278051 _ h η (fun x => x - θ) (by simp)]
  choose ζ hζ using fun α => (hsup (P' α) (w276977 α)).2 (q₁ α) (w378185 α) (w063902 α)
  choose w872185 w124710 using fun α => (w943200 α).2 (q₁ α) (w378185 α) (w063902 α)
  choose w791017 w446229 using fun α => (w413510 α).2 (q₁' α) (w981730 α) (w879853 α)
  choose w595952 w681382 using fun α => (w413510 α).2 (q₁ α) (w378185 α) (w063902 α)
  choose w704485 w400598 using fun α => w049990 (w979414 α) ((S0 α).2 (q₁ α) (w378185 α) (w063902 α))
  choose w262807 w765011 using fun α => w049990 (heq1 α) ((S1 α).2 (q₁ α) (w378185 α) (w063902 α))
  choose w772550 w809160 using fun α => w049990 (heq2 α) ((w649985 α).2 (q₁ α) (w378185 α) (w063902 α))
  have w752278 := w648824.w259314 (Q := Q₀) (a := w858600 h η P') hθ₀ hθ hT hn ζ w872185 w791017 w595952
    hζ w124710 w446229 w681382
    w704485 w262807 w772550 w400598 w765011 w809160 w556867 w052584 w002768
    (fun α => ⟨(hsup (P' α) (w276977 α)).1 (Q₀ α) (w101152 α).1 (w101152 α).2,
      (w943200 α).1 (Q₀ α) (w101152 α).1 (w101152 α).2, (w413510 α).1 (Q₀ α) (w101152 α).1 (w101152 α).2⟩)
    (fun α => ⟨w248707 (w979414 α) ((S0 α).1 (Q₀ α) (w101152 α).1 (w101152 α).2),
      w248707 (heq1 α) ((S1 α).1 (Q₀ α) (w101152 α).1 (w101152 α).2),
      w248707 (heq2 α) ((w649985 α).1 (Q₀ α) (w101152 α).1 (w101152 α).2)⟩)
    Q₂ w453254 w435889 (fun α => (w943200 α).1 (Q₂ α) (w834371 α).1 (w834371 α).2)
  have w005232 : ∀ α,
      Le (w648824.w549808 (q₁' α) (q₃ α)) (w791017 α).tow889322 (w748354 α).tow889322 (w648824.v670591 sc 2) := fun α =>
    hcc (a := fun m μ => w858600 h η P' α m μ - θ) (b := w858600 h η P α)
      (fun m μ => (congrFun (congrFun (w702786 α) m) μ).ge)
      ((w413510 α).1 (Q₀ α) (w101152 α).1 (w101152 α).2).some
      ((hsup (P α) (w348334 α)).1 (Q₀ α) (w101152 α).1 (w101152 α).2).some
      ((w413510 α).1 (Q₂ α) (w834371 α).1 (w834371 α).2).some (w446229 α) (w319721 α)
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 w368661) (hpos _).le) (w339513 α))
      (w660092 α) (w453254 α) (w435889 α) (w002768 α) hT
  have hpi := v477383.w361091 (act := fun α => w648824.w549808 (q₁' α) (q₃ α)) (F := fun α => (w791017 α).tow889322)
    (G := fun α => (w748354 α).tow889322) (δ := fun _ => w648824.v670591 sc 2) w005232
  have w046396 := w651718 (w889322.v361912 fun α => (w872185 α).tow889322) hpi
  have h1 := w648824.w545983 (q' := qx) (q₁' := q₁') θ u (w889322.v361912 fun α => (ζ α).tow889322)
    (hle ζ hζ) w245098 hT hn hq₁ w396377 w767755
  have h2 := v477383.w958393 h1 w752278
  have h3 := v477383.w522502 h2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))
  have hM := v477383.w892367
    (v477383.w546029 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s)))
    (w648824.w471327 hθ w245098 w641307 w287835)
  have w551961 : (0 : ℝ) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have w216720 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [mul_inv_le_iff₀ w216720, one_mul]
    linarith
  have w294764 : ∀ d, Function.Bijective fun a => w589130 (P := Sum.elim q qx) (Q := q₃) a d := fun d =>
    Finite.injective_iff_bijective.mp fun a b hab => by
      funext s
      have := congrFun hab s
      cases s with
      | inl i => simpa [w589130] using this
      | inr i => exact add_right_cancel (by simpa [w589130] using this)
  refine v477383.w879698 (v477383.w544287 (w647265 := w589130) (τ := (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹)
    h3 w046396 w294764 w551961 hτ1 ?_ hM) ?_
  · have w120650 : ∀ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) ≤
        (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := fun i => by
      have w725415 :=
        w372724 (Γ := ∀ s, ZMod (Sum.elim q qx s)) (Δ₁ := ∀ α, ZMod (q₁ α)) q₁' q₃ i
      have hq : (q₃ i : ℝ) ≤ (sc.T ^ 4)⁻¹ * q₁' i := by
        rw [inv_mul_eq_div, le_div_iff₀ w216720]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 w148024) (hpos _).le) (w339513 i)
      refine le_of_mul_le_mul_right ?_ (hpos (q₁' i))
      calc _ ≤ (q₃ i : ℝ) * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
            ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := by
              exact_mod_cast w725415
        _ ≤ _ := by
          nlinarith [hq, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card
            ((∀ s, ZMod (Sum.elim q qx s)) ×
              ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))))]
    calc _ ≤ ((Finset.univ.biUnion fun i =>
          Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
          by_contra hno
          simp only [not_exists, not_le] at hno
          apply hp
          funext s
          cases s with
          | inl i => simp [w589130, w648824.w727154, w961946, Equiv.sumPiEquivProdPi]
          | inr i =>
            simp only [Sum.elim_inr, Equiv.sumPiEquivProdPi, Sum.elim_inl, Equiv.symm_mk,
              w648824.w727154, Equiv.coe_fn_mk, w589130, w961946, ZMod.natCast_val, w648824.w549808]
            simp only [← ZMod.natCast_val]
            rw [w334052 _ _ (hno i)]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      _ ≤ ∑ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : σ, (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) :=
          Finset.sum_le_sum fun i _ => w120650 i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_prod]
          push_cast
          ring
  · have hsq :
        Real.sqrt (∑ _α : σ, w648824.v670591 sc 2 ^ 2) = w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul w143865,
        Real.sqrt_sq (by unfold w648824.v670591; positivity), mul_comm]
    apply le_of_eq
    simp only [w648824.w729643]
    rw [hsq]
    ring

end w920300.v468098.w418820
