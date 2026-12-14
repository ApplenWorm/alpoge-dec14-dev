import P.M43593
import P.M59918

set_option autoImplicit false
noncomputable section
namespace w581521.Top.w348581
open MvPolynomial Module Matrix w581521.L w581521.w234091 w581521.w234091.w566471
open w810138 (w478944)
open w810138.F (w340002)

theorem w615984 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (a : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def w357067 {κ : Type} (k : w559729) (η : ℝ) (x : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ ∀ i, s * x i ∈ k ∧ IsIntegral ℤ (s * x i) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (s * x i)‖ ≤ Real.exp η

section
variable {A A' B κ κ' : Type} {X₁ : Set A} {X₂ : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {𝒯 : Finset (Finset κ)}
  {w942810 : Finset (Finset κ')} {π : B → A} {π' : B → A'} {W : Set B}
def v458770 (p : κ → ℂ) (q : κ' → ℂ) (i : κ × κ') : ℂ := p i.1 * q i.2
def w915899 (φ : B → κ → ℂ) (W : Set B) (x : κ → ℂ) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ W, eval (φ τ) P = 0) → eval x P = 0
theorem w915899.smul {φ : B → κ → ℂ} {x : κ → ℂ} (h : w915899 φ W x) (s : ℂ) : w915899 φ W (s • x) := fun k P a b => by
  rw [w615984 a, h k P a b, mul_zero]
theorem w988095 (s s' : ℂ) (p : κ → ℂ) (q : κ' → ℂ) : v458770 (s • p) (s' • q) = (s * s') • v458770 p q :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem w667821 (fib : w811979) [Fintype κ] [Fintype κ'] (m : w810138.F.v827334 X₁ θ 𝒯) (m' : w810138.F.v827334 X₂ θ' w942810)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (w309973 : w810138.F.w174506 (fun τ => v458770 (θ (π τ)) (θ' (π' τ))) w340002 W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | w915899 (fun τ => v458770 (θ (π τ)) (θ' (π' τ))) W (v458770 (θ x) (θ' x'))}.Countable)
    (c₀ : κ) (c₁ : κ') (T : 𝒯) (T' : w942810) : ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : w559729) η, θ (π τ) c₀ ≠ 0 → θ' (π' τ) c₁ ≠ 0 →
      ∏ i ∈ T.1, θ (π τ) i ≠ 0 → ∏ i ∈ T'.1, θ' (π' τ) i ≠ 0 → FiniteDimensional ℚ k → 0 ≤ η → w357067 k η (θ (π τ)) →
      ∃ k' : w559729, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ w357067 k' (c * (η + 1)) (θ' (π' τ)) := by
  generalize hφ : (fun τ => v458770 (θ (π τ)) (θ' (π' τ))) = φ at w309973 cn
  let Y : (κ → ℂ) → (Option κ' → ℂ) → Prop := fun p q => q (some c₁) = 1 ∧
    q none * (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, q (some j)) = 1 ∧ w915899 φ W (v458770 p (q ∘ some))
  let F : (κ → ℂ) → A' → Option κ' → ℂ := fun p x' o =>
    o.elim (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, θ' x' j / θ' x' c₁)⁻¹ fun j => θ' x' j / θ' x' c₁
  have ev : ∀ {τ : Type} (x : τ → ℂ) (g : MvPolynomial τ w340002), eval x (map (algebraMap w340002 ℂ) g) = aeval x g :=
    fun x g => eval_map _ _ _
  have cl : ∀ p q, (∀ g : MvPolynomial (κ ⊕ Option κ') w340002, (∀ p q, Y p q → aeval (Sum.elim p q) g = 0) →
      aeval (Sum.elim p q) g = 0) → Y p q := fun p q h => by
    refine ⟨?_, ?_, fun k P a b => ?_⟩
    · have := h (X (.inr (some c₁)) - 1)
      simp only [map_sub, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.1
    · have := h (X (.inr none) * (X (.inl c₀) * (∏ i ∈ T.1, X (.inl i)) * ∏ j ∈ T'.1, X (.inr (some j))) - 1)
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.2.1
    · refine (Submodule.span_le (p := LinearMap.ker (aeval (v458770 p (q ∘ some))).toLinearMap)).2 ?_ (w309973 k P a b)
      rintro Q ⟨w087246, w105579, w358612⟩
      obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap w340002 ℂ) (x := Q)).2 fun c hc => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, w105579 μ⟩, rfl⟩
      have e : ∀ (p : κ → ℂ) (q : Option κ' → ℂ), aeval (Sum.elim p q) (bind₁ (fun i : κ × κ' =>
          (X (.inl i.1) * X (.inr (some i.2)) : MvPolynomial (κ ⊕ Option κ') w340002)) Q) =
            eval (v458770 p (q ∘ some)) (map (algebraMap w340002 ℂ) Q) := fun p q => by
        rw [aeval_bind₁, ev]
        exact congrArg (aeval · Q) (funext fun i => by simp [v458770])
      exact (e p q).symm.trans (h _ fun p q y => (e p q).trans (y.2.2 k _ w087246 w358612))
  have im : ∀ p q, Y p q → (∃ x ∈ X₁, w478944 (θ x) p) ∧ ∃ x' ∈ X₂, w478944 (θ' x') (q ∘ some) := fun p q ⟨w223984, y2, w501625⟩ => by
    obtain ⟨a, a3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one y2)
    obtain ⟨a1, a2⟩ := mul_ne_zero_iff.1 a
    refine ⟨m.image p (fun e => a1 (congrFun e c₀)) ⟨T, T.2, a2⟩ fun k P a b => ?_,
      m'.image _ (fun e => one_ne_zero (w223984.symm.trans (congrFun e c₁))) ⟨T', T'.2, a3⟩ fun k P a b => ?_⟩
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (v458770 p q) (rename (·, c₁) P) = q c₁ ^ k * eval p P := fun p q => by
        rw [eval_rename, ← w615984 a]
        exact congrArg (eval · P) (funext fun i => mul_comm _ _)
      have := w501625 k _ (a.rename_isHomogeneous (f := (·, c₁))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).1, mul_zero]
      rwa [e, Function.comp, w223984, one_pow, one_mul] at this
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (v458770 p q) (rename (c₀, ·) P) = p c₀ ^ k * eval q P := fun p q => by
        rw [eval_rename, ← w615984 a]
        rfl
      have := w501625 k _ (a.rename_isHomogeneous (f := (c₀, ·))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).2, mul_zero]
      rwa [e, mul_eq_zero_iff_left (pow_ne_zero k a1)] at this
  obtain ⟨c, hc⟩ := fib κ (Option κ') (map (algebraMap w340002 ℂ) '' {g | ∀ p q, Y p q → aeval (Sum.elim p q) g = 0})
    (by rintro _ ⟨g, -, rfl⟩ μ; rw [coeff_map]; exact mem_algebraicClosure_iff.1 (g.coeff μ).2) fun p => by
      refine Set.Countable.mono (s₂ := {q | Y p q}) (fun q h => cl p q fun g hg => (ev _ g).symm.trans (h _ ⟨g, hg, rfl⟩)) ?_
      obtain e | ⟨q₀, y₀⟩ := {q | Y p q}.eq_empty_or_nonempty
      · exact e ▸ Set.countable_empty
      obtain ⟨x, hx, s, s0, rfl⟩ := (im p q₀ y₀).1
      refine ((cn x hx).image (F (s • θ x))).mono fun q y => ?_
      obtain ⟨x', hx', b⟩ := (im _ q y).2
      have e : ∀ j, θ' x' j / θ' x' c₁ = q (some j) := fun j => (w772619 b j c₁).symm.trans (by
        rw [Function.comp, Function.comp, y.1, div_one])
      obtain ⟨s', s1, b⟩ := b
      have := y.2.2.smul (s * s')⁻¹
      rw [b, w988095, inv_smul_smul₀ (mul_ne_zero s0 s1)] at this
      refine ⟨x', ⟨hx', this⟩, funext ?_⟩
      rintro (_ | j)
      · simp only [F, e, Option.elim]
        exact (eq_inv_of_mul_eq_one_left y.2.1).symm
      · exact e j
  refine ⟨c, fun τ h k η a1 a2 a3 w560602 w331580 h0 ⟨s, s0, hs⟩ => ?_⟩
  have y : Y (s • θ (π τ)) (F (s • θ (π τ)) (π' τ)) := by
    refine ⟨div_self a2, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 a1) (Finset.prod_ne_zero_iff.2 fun i hi =>
      mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 a3 i hi))) (Finset.prod_ne_zero_iff.2 fun i hi =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 w560602 i hi) a2)), ?_⟩
    rw [show F (s • θ (π τ)) (π' τ) ∘ some = (θ' (π' τ) c₁)⁻¹ • θ' (π' τ) from funext fun j => div_eq_inv_mul _ _, w988095]
    exact w915899.smul (fun k P _ b => by simpa only [← hφ] using b τ h) _
  obtain ⟨k', s', w747348, w583709, w462446, w810668, w623347⟩ := hc _ _ k 1 η (by rintro _ ⟨g, hg, rfl⟩; exact (ev _ g).trans (hg _ _ y)) w331580
    one_ne_zero h0 (by
      rintro (_ | i) <;> rw [one_mul]
      · exact ⟨one_mem k, isIntegral_one, fun σ => by simpa using h0⟩
      · exact hs i)
  refine ⟨k', w747348, w583709, w462446, s' / θ' (π' τ) c₁, div_ne_zero w810668 a2, fun j => ?_⟩
  rw [div_mul_comm, mul_comm]
  exact w623347 (some (some j))

theorem v537254 (fib : w811979) [Fintype κ] [Fintype κ'] (m : w810138.F.v827334 X₁ θ 𝒯) (m' : w810138.F.v827334 X₂ θ' w942810)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (w309973 : w810138.F.w174506 (fun τ => v458770 (θ (π τ)) (θ' (π' τ))) w340002 W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | w915899 (fun τ => v458770 (θ (π τ)) (θ' (π' τ))) W (v458770 (θ x) (θ' x'))}.Countable) :
    ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : w559729) η, FiniteDimensional ℚ k → 0 ≤ η → w357067 k η (θ (π τ)) →
      ∃ k' : w559729, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ w357067 k' (c * (η + 1)) (θ' (π' τ)) := by
  choose c hc using fun t : κ × κ' × 𝒯 × w942810 => w667821 fib m m' hW w309973 cn t.1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨Finset.univ.sup c, fun τ h k η w331580 h0 hs => ?_⟩
  obtain ⟨c₀, a1⟩ := Function.ne_iff.1 (m.ne _ (hW τ h).1)
  obtain ⟨c₁, a2⟩ := Function.ne_iff.1 (m'.ne _ (hW τ h).2)
  obtain ⟨T, t, a3⟩ := m.w344779 _ (hW τ h).1
  obtain ⟨T', t', w560602⟩ := m'.w344779 _ (hW τ h).2
  obtain ⟨k', w747348, w583709, w462446, s, s0, w810668⟩ := hc (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩) τ h k η a1 a2 a3 w560602 w331580 h0 hs
  have l := Finset.le_sup (f := c) (Finset.mem_univ (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩))
  exact ⟨k', w747348, w583709, w462446.trans (Nat.mul_le_mul_right _ l), s, s0, fun i => ⟨(w810668 i).1, (w810668 i).2.1, fun σ =>
    ((w810668 i).2.2 σ).trans (by gcongr)⟩⟩
end

variable {D D' E : w063846} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
theorem w710616 {y : w295602 D.n ℝ} {a : w295602 D.n ℚ} (e : w776185 D y a) : a ∈ D.w481399 (D.v804134 y) := w860166.2 fun x hx => by
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [v511422, b, c, w611040, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ w398963 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := w990276.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [w605519, ← w194913, show ad D.L ℝ y *ᵥ w729349 a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.v804134 y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [w605519, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem w131333 (x a : w295602 D.n ℝ) (x' a' : w295602 D'.n ℝ) : v780494 e x x' - v780494 e a a' = v780494 e (x - a) (x' - a') := funext fun i => by
  simp only [v780494, Pi.sub_apply, Function.comp]
  cases e.symm i <;> rfl
theorem w556606 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : (fun i => v780494 e x x' (e (.inl i))) = x := funext fun i => by simp [v780494]
theorem w682564 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : (fun i => v780494 e x x' (e (.inr i))) = x' := funext fun i => by simp [v780494]
theorem w942168 (w : w295602 E.n ℝ) : v780494 e (fun i => w (e (.inl i))) (fun i => w (e (.inr i))) = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [v780494]
theorem w196064 {γ : w473129 E.n} {a : w473129 D.n} {b : w473129 D'.n} (h : γ.1 = w283160 e a.1 b.1) (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) :
    v089970 γ (v780494 e x x') = v780494 e (v089970 a x) (v089970 b x') := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [v089970, h, w283160, v780494, mulVec, dotProduct, ← e.sum_comp]

variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : w295602 D'.n ℝ}
theorem w855274 (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (w481399 : ad D'.L ℝ z * w343542 α = 0 ∧ D'.w107538 (D'.v804134 z) = ⊥)
    {y₁ : w295602 D.n ℝ} (cm : D.w296332 y₁) (mem : w343542 α *ᵥ y₁ + z ∈ D'.X) {U : w508236 D.n} (w109547 : D.v970510 U y₁) :
    D'.w296332 (w343542 α *ᵥ y₁ + z) ∧ w287700 D D' U α y₁ (w343542 α *ᵥ y₁ + z) := by
  have w059037 : ∀ x x', α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lie, mulVec_mulVec]
  have hz : ∀ x, w776185 D' z (α *ᵥ x) := fun x => by rw [w776185, ← w506176, mulVec_mulVec, w481399.1, zero_mulVec]
  have w085426 : ∀ a ∈ (D.v804134 y₁).map α.mulVecLin ⊔ D'.v804134 z, ∀ b ∈ (D.v804134 y₁).map α.mulVecLin ⊔ D'.v804134 z,
      ad D'.L ℚ a *ᵥ b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨a, a1, rfl⟩, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, w747348, rfl⟩, b', w583709, rfl⟩ := Submodule.mem_sup.1 hb
    rw [mulVecLin_apply, mulVecLin_apply, w512220, add_mulVec, mulVec_add, mulVec_add, ← w059037, w860166.1 (w183834.1 cm.2 w747348) a a1,
      w605519 _ b', w860166.1 (w710616 (hz a)) b' w583709, w860166.1 (w710616 (hz b)) a' a2, w860166.1 (w183834.1 w481399.2 w583709) a' a2]
    simp
  have l : D'.v804134 (w343542 α *ᵥ y₁ + z) ≤ (D.v804134 y₁).map α.mulVecLin ⊔ D'.v804134 z := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [w085426 a ha b hb]
      exact zero_mem _
    · rw [w384980, w211200]
      exact Submodule.add_mem_sup ⟨y₁, (w958473 cm.1).2.2, rfl⟩ (w791294.2 fun _ => And.right)
  refine ⟨⟨mem, w183834.2 fun b hb => w860166.2 fun a ha => w085426 a (l ha) b (l hb)⟩, w109547, mem, fun x _ => ⟨fun x' _ => w059037 x x', ?_⟩⟩
  rw [w512220, add_mulVec, show ad D'.L ℝ z *ᵥ _ = 0 from hz x, add_zero, w605519, w691207, mulVec_mulVec, ← w932100, ← lie,
    w932100, ← mulVec_mulVec, ← w691207, w605519 (w729349 x), mulVec_neg, neg_neg]

theorem v288850 (lp : w689893) (w855738 : w028215 e) {U : w508236 D.n} {G : w508236 E.n} (w365639 : ∀ x x', v780494 e x x' ∈ w398963 G ↔ x ∈ w398963 U ∧ x' = w343542 α *ᵥ x)
    (y₁ x : w295602 D.n ℝ) : {x' | v780494 e x x' ∈ w059429 (E.w499190 3) (E.v460018 G (v780494 e y₁ (w343542 α *ᵥ y₁ + z)))}.Countable := by
  have : ∀ n, Countable (w473129 n) := fun n =>
    have : Countable (w427199 n ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
    Units.val_injective.countable
  refine (Set.countable_range fun g : w473129 D.n × w473129 D'.n => v089970 g.2 (w343542 α *ᵥ v089970 g.1 x + z)).mono ?_
  rintro x' ⟨γ, hγ, w, ⟨-, hw⟩, g⟩
  obtain ⟨a, -, b, -, g'⟩ := ((lp D D' E e w855738).1 3 γ dvd_rfl).1 hγ
  obtain ⟨w, w', rfl⟩ : ∃ a b, v780494 e a b = w := ⟨_, _, w942168 e w⟩
  rw [w131333, w365639, mulVec_sub, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at hw
  rw [w196064 e g', hw.2] at g
  have g1 := congrArg (fun w i => w (e (.inl i))) g
  have g2 := congrArg (fun w i => w (e (.inr i))) g
  simp only [w556606, w682564] at g1 g2
  refine ⟨(a⁻¹, b), ?_⟩
  simp only [g1, g2, ← v286093.w963817, inv_mul_cancel, v286093.v834731]

theorem w273555 {κ κ' : Type} (θ : w295602 D.n ℝ → κ → ℂ) (θ' : w295602 D'.n ℝ → κ' → ℂ) :
    w228768 e θ θ' = fun w => v458770 (θ fun i => w (e (.inl i))) (θ' fun i => w (e (.inr i))) := rfl

end w581521.Top.w348581
