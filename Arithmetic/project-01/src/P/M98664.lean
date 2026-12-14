module
public import P.M81352
public import P.M21370

noncomputable section
namespace w439130.w611278.w561494
open Dual IntermediateField Filter
open scoped NNReal

namespace v722125

variable {F : Type} [Field F] [Algebra w687479 F]

theorem w616000 (G : v819083 F) {ν : F →ₐ[w687479] F} {q : ℕ} (hν : G.pt ν = q • G.pt (AlgHom.id w687479 F))
    {Ω : Type} [Field Ω] [Algebra w687479 Ω] (x : F →ₐ[w687479] Ω) (n : ℕ) :
    G.pt (x.comp (ν ^ n)) = q ^ n • G.pt x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have h : x.comp (ν ^ (n + 1)) = (x.comp ν).comp (ν ^ n) := by
      rw [pow_succ', AlgHom.comp_assoc]; rfl
    rw [h, ih, ← G.map_pt, hν, map_nsmul, G.map_pt, AlgHom.comp_id, smul_smul, ← pow_succ]

theorem w944072 (G : v819083 F) {Ψ : Type} [Field Ψ] [Algebra w687479 Ψ] (τ : Ψ ≃ₐ[w687479] Ψ) (c : F →ₐ[w687479] Ψ)
    (D : G.P Ψ) (hc : G.pt ((τ : Ψ →ₐ[w687479] Ψ).comp c) = G.pt c + D) (hD : G.map (τ : Ψ →ₐ[w687479] Ψ) D = D) (k : ℕ) :
    G.pt (((τ ^ k : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp c) = G.pt c + k • D := by
  induction k with
  | zero =>
    have h : ((τ ^ 0 : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp c = c := by ext y; simp
    rw [h, zero_smul, add_zero]
  | succ k ih =>
    have h : ((τ ^ (k + 1) : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp c =
        (τ : Ψ →ₐ[w687479] Ψ).comp (((τ ^ k : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp c) := by
      ext y; simp [pow_succ', AlgEquiv.mul_apply]
    rw [h, ← G.map_pt, ih, map_add, G.map_pt, hc, map_nsmul, hD, succ_nsmul]
    abel

theorem w218273 {Ψ : Type} [Field Ψ] [Algebra w687479 Ψ] (W : Valuation Ψ ℝ≥0) (τ : Ψ ≃ₐ[w687479] Ψ) {ρ : ℝ≥0}
    (hρ : ρ < 1) (h : ∀ f, W (τ f - f) ≤ ρ * W f) (k : ℕ) (y : Ψ) : W ((τ ^ k) y) = W y := by
  have one : ∀ y, W (τ y) = W y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hlt : W (τ y - y) < W y := (h y).trans_lt (mul_lt_of_lt_one_left (W.pos_iff.2 hy) hρ)
      calc W (τ y) = W ((τ y - y) + y) := by rw [sub_add_cancel]
        _ = W y := W.map_add_eq_of_lt_right hlt
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, one, ih]

theorem w052838 (hR : w550675) (hL : w136044) : w008567 := by
  intro K hP w204204 w963781 hT hC F _ _ G s g Ω _ _ w₀ a a' ν m η hm hν hfix hch ha ha' w740289 f hf
  obtain ⟨T, w236722⟩ := hch
  have basis := w236722.frame.basis
  obtain ⟨Ψ, _, _, W, c, e, τ, ρ, hW, w179694, w559697, hcc, w020018, w242877, hρ, w556183⟩ := w740289
  have w895246 : ∀ n z, η ((ν ^ n) z) = η z := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, ih]; exact DFunLike.congr_fun hfix z
  have w691610 : ∀ z, W (e z) = w₀ z := fun z => DFunLike.congr_fun w179694 z
  have w367524 : ∀ y : F →ₐ[w687479] Ω, w578634 w₀ y = η → ∀ n, w578634 w₀ (y.comp (ν ^ n)) = η := fun y hy n =>
    Valuation.ext fun z => (DFunLike.congr_fun hy ((ν ^ n) z)).trans (w895246 n z)
  have w473606 : ∀ (k : ℕ) z, (τ ^ k) (e z) = e z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, w020018]
  have w463609 : ∀ (k : ℕ) (y : F →ₐ[w687479] Ω), ((τ ^ k : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp (e.comp y) = e.comp y :=
    fun k y => AlgHom.ext fun z => w473606 k (y z)
  have w721023 : G.pt ((τ : Ψ →ₐ[w687479] Ψ).comp c) = G.pt c + (G.pt (e.comp a') - G.pt (e.comp a)) := by
    rw [w242877, map_sub, G.map_pt, G.map_pt]
  have hD : G.map (τ : Ψ →ₐ[w687479] Ψ) (G.pt (e.comp a') - G.pt (e.comp a)) = G.pt (e.comp a') - G.pt (e.comp a) := by
    rw [map_sub, G.map_pt, G.map_pt]
    rw [show (τ : Ψ →ₐ[w687479] Ψ).comp (e.comp a') = e.comp a' from w463609 1 a',
      show (τ : Ψ →ₐ[w687479] Ψ).comp (e.comp a) = e.comp a from w463609 1 a]
  obtain ⟨Φ, _, _, γ, α, w695666⟩ := (hP F F).1 g T basis
  obtain ⟨ι, hι⟩ := G.neg
  have w863103 : ∀ {Ω' : Type} [Field Ω'] [Algebra w687479 Ω'] (x : F →ₐ[w687479] Ω'), G.pt (x.comp ι) = -G.pt x := by
    intro Ω' _ _ x; rw [← G.map_pt, hι, map_neg, G.map_pt, AlgHom.comp_id]
  have w440947 : ∀ y, ι (ι y) = y := fun y =>
    DFunLike.congr_fun (G.injective (ι.comp ι) (AlgHom.id w687479 F) (by rw [w863103, hι, neg_neg])) y
  have w736174 := ((hP F F).2 Φ γ α).2.1.1 w695666
  have w994476 := ((hP F F).2 Φ γ α).1 w736174.1
  have w701343 : v873174 (α.comp ι) γ := by
    intro n x hx
    exact w994476 n (ι ∘ x) (hx.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))
  have w370625 : Set.range (α.comp ι) = Set.range α := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨ι z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨ι z, by simp [w440947]⟩
  have w200537 : w919700 (α.comp ι) γ :=
    ((hP F F).2 Φ (α.comp ι) γ).2.1.2 ⟨w701343, by rw [w370625, Set.union_comm]; exact w736174.2⟩
  obtain ⟨τ₀, -, w495944, w242663⟩ := hT F G s g T F Φ (α.comp ι) γ (AlgHom.id w687479 F) basis w200537
  have w860913 : G.pt ((τ₀ : Φ →ₐ[w687479] Φ).comp (α.comp ι)) = G.pt γ - G.pt α := by
    rw [w242663, w863103, AlgHom.comp_id]; abel
  have gen : adjoin w687479 (Set.range ((τ₀ : Φ →ₐ[w687479] Φ).comp (α.comp ι)) ∪ Set.range γ) = ⊤ :=
    (((hP F F).2 Φ _ γ).2.1.1 w495944).2
  have lift : ∀ y : F →ₐ[w687479] Ω, ∃ l : Φ →ₐ[w687479] Ψ, l.comp γ = c ∧ l.comp α = e.comp y := fun y =>
    ((hP F F).2 Ψ c (e.comp y)).2.2 Φ γ α w695666
      ((w204204 F F Ψ c (e.comp y) s W hW fun n x h e' => w559697 n x h (y ∘ e')).2.2 g hcc)
  choose L w320053 w770479 using lift
  have key : ∀ y : F →ₐ[w687479] Ω, w578634 w₀ y = η → v767183 s (w578634 W (L y)) ∧ v810589 s (w578634 W (L y)) γ α ∧
      w578634 (w578634 W (L y)) γ = w578634 W c ∧ w578634 (w578634 W (L y)) α = η := by
    intro y hy
    have w972647 : ∀ z, L y (γ z) = c z := fun z => DFunLike.congr_fun (w320053 y) z
    have w593438 : ∀ z, L y (α z) = e (y z) := fun z => DFunLike.congr_fun (w770479 y) z
    refine ⟨⟨fun c' => (congrArg W ((L y).commutes c')).trans (hW.1 c'), fun x => hW.2 (L y x)⟩, ?_,
      Valuation.ext fun z => congrArg W (w972647 z),
      Valuation.ext fun z => (congrArg W (w593438 z)).trans ((w691610 _).trans (DFunLike.congr_fun hy z))⟩
    intro n x hx e'
    have h1 := w559697 n x (fun cc => (congrArg W (w972647 _)).symm.trans (hx cc)) (y ∘ e')
    show W (L y (∑ i, γ (x i) * α (e' i))) = Finset.univ.sup fun i => W (L y (α (e' i)))
    simp only [map_sum, map_mul, w972647, w593438]
    exact h1
  have w158220 : ∀ y : F →ₐ[w687479] Ω, w578634 w₀ y = η → w578634 W (L y) = w578634 W (L a) := by
    intro y hy
    have w488808 := key a ha
    have w983981 := key y hy
    exact w963781 F F Φ γ α s (w578634 W (L a)) w488808.1 g (w578634 W (L y)) w983981.1 w695666 (by rw [w488808.2.2.1]; exact hcc) w488808.2.1
      w983981.2.1 (by rw [w983981.2.2.1, w488808.2.2.1]) (by rw [w983981.2.2.2, w488808.2.2.2])
  have w972647 : ∀ (y : F →ₐ[w687479] Ω) z, L y (γ z) = c z := fun y z => DFunLike.congr_fun (w320053 y) z
  have w593438 : ∀ (y : F →ₐ[w687479] Ω) z, L y (α z) = e (y z) := fun y z => DFunLike.congr_fun (w770479 y) z
  have lval : ∀ n, w578634 W (L (a.comp (ν ^ n))) = w578634 W (L a) := fun n => w158220 _ (w367524 a ha n)
  have w168183 : ∀ n, w578634 W (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp (L (a'.comp (ν ^ n)))) =
      w578634 W (L a) := fun n => (Valuation.ext fun z =>
        w218273 W τ hρ w556183 ((s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) z)).trans (w158220 _ (w367524 a' ha' n))
  have w166342 : ∀ k : Φ →ₐ[w687479] Ψ, G.pt (k.comp ((τ₀ : Φ →ₐ[w687479] Φ).comp (α.comp ι))) =
      G.pt (k.comp γ) - G.pt (k.comp α) := fun k => by rw [← G.map_pt, w860913, map_sub, G.map_pt, G.map_pt]
  have agree : ∀ n z, (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp (L (a'.comp (ν ^ n))))
      ((τ₀ : Φ →ₐ[w687479] Φ).comp (α.comp ι) z) = L (a.comp (ν ^ n)) ((τ₀ : Φ →ₐ[w687479] Φ).comp (α.comp ι) z) := by
    intro n z
    refine DFunLike.congr_fun (G.injective
      ((((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp (L (a'.comp (ν ^ n)))).comp
        ((τ₀ : Φ →ₐ[w687479] Φ).comp (α.comp ι)))
      ((L (a.comp (ν ^ n))).comp ((τ₀ : Φ →ₐ[w687479] Φ).comp (α.comp ι))) ?_) z
    rw [w166342, w166342, AlgHom.comp_assoc, w320053, AlgHom.comp_assoc, w770479, w463609, w320053, w770479, w944072 G τ c _ w721023 hD,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, w616000 G hν, w616000 G hν, smul_sub]
    abel
  have conv := hL Φ Ψ W (w578634 W (L a)) (fun n => L (a.comp (ν ^ n)))
    (fun n => ((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp (L (a'.comp (ν ^ n))))
    _ lval w168183 gen (by
      rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩) ε hε
      · exact Eventually.of_forall fun n => by
          beta_reduce
          rw [agree n z, sub_self, map_zero]
          exact zero_le
      · have hcz : W (c z) + 1 ≠ 0 := by positivity
        obtain ⟨n₀, hn₀⟩ := hC Ψ s W τ ρ (ε / (W (c z) + 1)) hW hρ (div_pos hε (by positivity)) w556183
        refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
        have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp (L (a'.comp (ν ^ n)))) (γ z) =
            (τ ^ s.p ^ (m * n)) (c z) := by
          rw [pow_mul]
          show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (γ z)) = _
          rw [w972647]
        beta_reduce
        rw [e2, w972647]
        calc _ ≤ ε / (W (c z) + 1) * W (c z) := hn₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm)) (c z)
          _ ≤ ε / (W (c z) + 1) * (W (c z) + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
          _ = ε := div_mul_cancel₀ ε hcz)
  have close : ∀ᶠ n in atTop, ∀ i, w₀ (a ((ν ^ n) (T i)) - a' ((ν ^ n) (T i))) < 1 := by
    rw [eventually_all]; intro i
    filter_upwards [conv (α (T i)) (1 / 2) (by norm_num)] with n hn
    have e1 : L (a.comp (ν ^ n)) (α (T i)) = e (a ((ν ^ n) (T i))) := w593438 _ _
    have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[w687479] Ψ) : Ψ →ₐ[w687479] Ψ).comp (L (a'.comp (ν ^ n)))) (α (T i)) =
        e (a' ((ν ^ n) (T i))) := by
      show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (α (T i))) = _
      rw [w593438]; exact w473606 _ _
    beta_reduce at hn
    rw [e1, e2, ← map_sub, w691610] at hn
    rw [Valuation.map_sub_swap]
    exact hn.trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := close.exists
  have w290733 : w549286 s.v η (fun i => (ν ^ n) (T i)) := by
    intro P
    rw [← MvPolynomial.comp_aeval_apply, w895246]
    exact w236722.w290733 P
  have indep : AlgebraicIndependent w687479 (fun i => (ν ^ n) (T i)) := by
    rw [algebraicIndependent_iff]
    intro P hP0
    by_contra w713276
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 w713276
    have h := w290733 P
    rw [hP0, map_zero] at h
    have hle : s.v (P.coeff d) ≤ 0 :=
      (Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)).trans h.symm.le
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  exact hR F Ω s η w₀ a a' g _ (((K.w625828 w687479 F g T).2.2 basis).2.1 _ indep) w290733 ha hn f hf

end v722125

public theorem w307627 : w008567 := v722125.w052838 v722125.w813560 v722125.w176128

end w439130.w611278.w561494
