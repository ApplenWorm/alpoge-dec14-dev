import P.M37784
import P.M81736
import P.M14342
import P.M76866
import P.M42647
import P.M48846
import P.M74715

namespace w595962

open w814108 w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 NumberField Height

theorem w589780 {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ} (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, w623600 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := w823596.w450817.v049468 hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl, (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((w439130.w060234.w677230 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_, fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem w746667 (e : w340002 →+* ℂ) (σ : RingAut ℂ) : ∃ γ : RingAut w340002, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ w340002 := IsAlgClosure.normal ℚ w340002
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal w340002).toRingEquiv, τ.restrictNormal_commutes w340002⟩

variable {K : w870640} {A : w807688.w589644 K} {e : w340002 →+* ℂ} {g k N M : ℕ}

theorem w683817.w838677 (F : w683817 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : w807688.w207321 A, N • P = 0 ∧ w807688.w300491.map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.w930496.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_, (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.w151986 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : v589840 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem w683817.w945790 [NumberField K] (F : w683817 A e g) {X : v748001 g k _ _}
    (c : F.v372544 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : w807688.w793557 K) (E : w807688.v200799 w), n < E.p → w807688.w966096 A w) :
    ∃ (L : w870640) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (w352827 D * (n * n.factorial + n + 1)) ∧ ∀ σ : w807688.v050344 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := w209888.w115726 w123946.v490912 (w321856 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ := w235671 (DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 (w321856 A))) fin
    ((w123946.v490912 _ (w321856 A) _ N₀).2.le.trans (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (w209888.w962414 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := w455671 K n
  refine ⟨L, ‹_›, deg, w146794 hK size (w334835 deg S fun w hw hf γ i => (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.w838677 N₀ hy
  obtain ⟨γ, hγ⟩ := w746667 e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : w807688.v419327 K) • P = P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine w807688.w300491.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (w807688.w756521 e) P.v207258) =
    CategoryTheory.CategoryStruct.comp (w807688.w756521 e)
      (CategoryTheory.CategoryStruct.comp (w807688.w756521 (γ : w340002 →+* w340002)) P.v207258)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : w340002 →+* w340002) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem v748001.w108757 {C : Type} [AddCommGroup C] {Γ} (X : v748001 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.v414582 b x = 0 ∨ ∃ (n : ℤ) (r : w529675 (Fin g) M), X.v414582 b x = ex (1 / M ^ 2) ^ n * w071700 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = v422919 M l := by
    rw [v422919, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold v748001.v414582
  split_ifs
  · exact .inr (w791820 X.w499241 _ b ▸ w480518 X.w499241 M₀ d l b)
  · exact .inl rfl

theorem v748001.w777464 {C : Type} [AddCommGroup C] {Γ} (X : v748001 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (w071700 M X.Ω b₀)⁻¹ * X.v414582 a x = z.i y ∧ logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  rw [eq] at hκ
  rcases X.w108757 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← w368857,
      w561525.w001669 (t := 0) 1 (by push_cast; field_simp; ring), w561525.w287139])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ w568087, mul_left_comm, inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (w747388 _ _ _)

theorem v748001.w199899 {C : Type} [AddCommGroup C] {Γ} (X : v748001 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {c ε θ} (w457948 : w558391 e X.Ω c ε θ) {b₀} (n₀ : w071700 M X.Ω b₀ ≠ 0) (a) {m : ℕ} (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((w071700 M X.Ω b₀)⁻¹ • X.v414582 a) x) := by
  have alg (y : w340002) : IsAlgebraic ℚ (e y) := ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have w456816 (j : ℕ) (r : w529675 (Fin g) j) : w071700 j X.Ω r = c * e (θ (w837989 r)) :=
    .trans (congrArg (w385834 X.Ω) (by ext <;> simp [v749107, v382633, w837989])) (w457948.w456816 (w837989 r))
  have root (j : ℕ) : ex (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) := ((w457948.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.w108757 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [w456816] at n₀
  rw [v, w456816 M, w456816 (M * m), root, mul_left_comm, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

theorem w936717 {β : ℕ → ℕ} (hβ : Computable β) (h : w873559 β) : w894579 β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := w072379
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * β n)).factorial * β n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (w352827 D * (n * n.factorial + n + 1)) + (w032286 (β n + t) + 3 ^
        (w352827 (w032286 (β n + t)) * (n * n.factorial + n + 1))) + (H n t + (β n + β n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * β x.1)).factorial * β x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable w032286 := by
      unfold w032286
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (w352827 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := w571240
      generalize w352827 = τ at this ⊢
      fun_prop
    exact ⟨_, w686899.add (w686899.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (w686899.add (hβ.comp .fst) .snd)))))
      (w686899.add hH (by fun_prop : Computable fun x : ℕ × ℕ => β x.1 + β x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb hg hK good k M X M₀ w427199 d c => ?_⟩
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, w985445, w126281, fix⟩ := F.w945790 c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans w427199
  have w376869 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have w032781 (m : v589840 (w807688.dim A) → ℤ) :
      w443008 X.Ω (w502884 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, w242173.K.w443008]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : v589840 (w807688.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.w499241.w867373
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (w032781 (Sum.elim l.1 l.2))⟩
  have exp (m : v589840 (w807688.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← w032781, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb hg hK good F.w930496 X.Ω ⟨X.w499241, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := w455671 K n
  obtain ⟨e', ε, _, _, Y, ρ, w774495, eq', -, r⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := F.exp) rfl
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ X.w499241 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, w739387⟩ := w360514 (n := β n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left w427199) w376869 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (w774495.v482476 X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => w774495.w384715 X.ne_zero r
  replace w739387 := w146794 hK size w739387
  replace eq := eq.trans eq'
  have w457948 := eq' ▸ Y.w457948
  generalize 3 ^ (w352827 D * _) = x₁, 3 ^ (w352827 _ * _) = x₂, w032286 _ = x₃ at b deg w739387 w126281
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.w499241 (eq ▸ low.mono (by omega)) (w480844 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := w589780 z.i hL (w739387.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := w589780 (B := B) (e.comp (algebraMap L' w340002)) (w985445.trans (by omega))
    (w126281.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := w348589 o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (w807244 X.w499241 (even_iff_two_dvd.2 (.trans (by decide) w376869)) M₀)
  have val := fun a x => X.w777464 M₀ d z eq b₀ a (x := x)
  refine ⟨(w071700 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((w412408 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.w199899 M₀ d w457948 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end w595962
