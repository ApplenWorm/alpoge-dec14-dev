import P.M22286
import P.M91928
import P.M38716
import P.M81176
import P.M63759

set_option autoImplicit false
noncomputable section
namespace w872523.P.w515290
open Matrix w123946 w242173.K w892023 w217432 v790910 w357067 w357067.w664428 Module
open w810138 (w613553)
variable {K M : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ w632472 A e} {t : (α → ℚ) →+ v790910.w207321 A}

variable (P j v t) in
structure w594461 : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, w300491.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ w632472 A e), w236420 (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem w402793 (b : w269095 A X π) (y : w594461 P j v t) : ∃ (T : w811617 (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ w443008 X.Ω (v382633 a) := by
  obtain ⟨j', tr, hπ⟩ := b.w464246
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ w443008 X.Ω (v382633 a)) = w300491.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ w443008 X.Ω (v382633 a) := fun a => by
    obtain ⟨d, d0, hd⟩ := w663529.w876982 a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ w443008 X.Ω (v382633 a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [w443008, v382633, w242173.K.w040329, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => w350878 A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ w123946.w829584 _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, w648181] at this
  obtain ⟨m, hm⟩ := this
  exact w755921 n _ (congrFun hm i)

theorem v537254 [NumberField K] [NumberField M] (w210557 : w023956) {W : w810138.w300491 h} {φ : Fin 8 → w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g)}
    (z : w265173 X π W φ l) {k : w810138.w645496.w870640} (L : w911996 (w872523.w409063 k) α) (y : w594461 P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : w872523.w409063 k → v419327 K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (w384715 : ∀ σ, w925012 ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      w293067 N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : w704268 k L := by
  obtain ⟨T, N₀, hT⟩ := w402793 z.w774495 y
  obtain ⟨c, θ, w457948, lw⟩ := z.v008408
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, w109557, w595411⟩ := w581521.w418758.w181856 (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := w595411.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w109557.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (w613553 h) ℤ, ∀ i x, v930430 ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : v930430 ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB w595411
  obtain ⟨S, hS⟩ : ∃ S : Matrix (w613553 g) α ℚ, ∀ i x, co ((S * v930430 ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact v376252 fun x x' => by simpa only [← w640626, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact v957874 z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, w105844, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (w384715 σ)
  obtain ⟨u, mk, hu⟩ := w538610 w457948 (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (w938414.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift w210557 mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => v796793 hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (w577538 dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : w613553 h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← w154257]
  rw [← hu N N.2.ne', ← w154257, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : v790910.dim A = g) : ∃ k : w810138.w645496.w870640, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : v419327 K, (∀ x, e x ∈ k → γ.1 x = x) → w357067.w664428.w409063 A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, w273849, -⟩ := w814108.w512005 (K := K) (by norm_num) one
  have w376869 : 8 ≠ 0 := by norm_num
  have fin := w209888.w115726 w123946.v490912 A w376869
  obtain ⟨K₂, _, le₂, w468718, w660804⟩ := w814108.w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)).comp (w217432.v163401 le₁)) fin (d ▸ (w123946.v490912 _ A _ w376869).2.le)
    ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact w468718.trans (Nat.mul_le_mul_left _ w273849)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(w660804 ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end w872523.P.w515290
