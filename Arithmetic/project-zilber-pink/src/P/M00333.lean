import P.M86399

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w958879 w851393 w022064 v510590 w109801 v019152)
open w230523 (v407895 w011396 v099498 w062698)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w382528 (h0 : v019152) {κ : Type} [Fintype κ] {k : w642562.w870640} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : w816339 k x) (ne : x ≠ 0) :
    w851393 (w022064 x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  exact (h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩, fun a b => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, div_mem (h _ _) (h _ _)⟩ : k))⟩

theorem w205843 (h0 : v019152) (h1 : v998734) {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : w642562.w870640} [FiniteDimensional ℚ k] {x : κ → ℂ}
    (h : w816339 k x) {y : κ' → ℂ} (ne : y ≠ 0) (f : κ' → κ) {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, x (f i) = y i * s) :
    w851393 y ∧ w958879 y ≤ w958879 (w022064 x) ∧ w816339 k y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have r : ∀ a b, y a / y b = w022064 x (f a, f b) := fun a b => by rw [w022064, e, e, mul_div_mul_right _ _ s0]
  have a := (h1.1 _ _ ((y i)⁻¹ • y) _ 0 (w510856 fun a => ⟨1, 1, (f a, f i), one_ne_zero, one_pow 1, by
    rw [← r, one_mul, div_eq_inv_mul]; rfl⟩)).2 (w382528 h0 h (Function.ne_iff.2 ⟨f i, e i ▸ mul_ne_zero hi s0⟩))
    (smul_ne_zero (inv_ne_zero hi) ne)
  have b := (h1.2.1 _ _ a.1).1 _ hi
  rw [smul_inv_smul₀ hi] at b
  exact ⟨b.1, b.2.trans_le (by simpa using a.2), fun a b => r a b ▸ h _ _⟩

theorem w117498 {I : Type} [Fintype I] (k : w642562.w870640) [FiniteDimensional ℚ k] {P : I → w642562.w870640 → Prop} {b : ℕ}
    (h : ∀ i, ∃ K : w642562.w870640, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b ∧ ∀ K', K ≤ K' → P i K') :
    ∃ K : w642562.w870640, FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * b ^ Fintype.card I ∧ ∀ i, P i K := by
  classical
  choose K f d h using h
  suffices H : ∀ s : Finset I, ∃ L : w642562.w870640, FiniteDimensional ℚ L ∧ k ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ k * b ^ s.card ∧ ∀ i ∈ s, K i ≤ L from
    (H Finset.univ).imp fun L H => ⟨H.1, H.2.1, H.2.2.1, fun i => h i L (H.2.2.2 i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, w079641, w166225⟩ := ih
    refine ⟨L ⊔ K a, inferInstance, le_sup_of_le_left l1, (IntermediateField.finrank_sup_le _ _).trans ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun i hi => le_sup_of_le_left (w166225 i hi)⟩⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul w079641 (d a)

theorem w236918 (h0 : v019152) (w207706 : w230523.w931733) {M : ℕ} {k : w642562.w870640} {τ : w300491 g} (hk : w231743 M k τ) (ne : w814753 M τ ≠ 0) {X : ℝ}
    (d : Module.finrank ℚ k ≤ X) (h : w958879 (w814753 M τ) ≤ X) : v489348 M k τ (X * X) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  have := hk.2.1
  have : NumberField k := {}
  have w253539 : (fun i => (⟨_, hk.2.2.2 c i⟩ : k)) ≠ 0 := fun h => div_ne_zero hc hc (congrArg Subtype.val (congrFun h c))
  obtain ⟨s, s0, hs⟩ := w207706 k _ _ w253539
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rw [((h0.1 _ _).1 _ ⟨k, this, _, _, hc, w253539, fun i => (mul_div_cancel₀ _ hc).symm, (div_mul_cancel₀ _ d0.ne').symm⟩).1,
    div_le_iff₀ d0] at h
  refine ⟨mul_self_nonneg X, s / w814753 M τ c, div_ne_zero (fun h => s0 (Subtype.ext h)) hc, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_mem s.2 (hk.2.2.2 c i), (hs i).1.map (k.val.restrictScalars ℤ), fun σ =>
    ((hs i).2 (σ.toRingHom.comp k.val.toRingHom)).trans (Real.exp_le_exp.2 (h.trans (by gcongr; linarith)))⟩

theorem w361507 {M : ℕ} (M0 : 0 < M) {τ : w300491 g} {C t : ℝ} (h : ∀ y, Real.exp (-t) ≤ ‖v892529 M τ y‖ ∧ ‖v892529 M τ y‖ ≤ C) (P x) :
    ∃ a, ‖w645496.w309952 τ x‖ ≤ Real.exp (C + t) * ‖v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M P a‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖v892529 M τ P a‖
  have a1 := (h P).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha)
  have a2 := (norm_le_pi_norm _ fun _ => ⟨0, M0⟩).trans (h x).2
  rw [w924053] at a1 a2
  rw [v510590, show (fun _ => ((⟨0, M0⟩ : Fin M) : ℕ) : w613553 g → ℤ) = 0 from rfl, w540329] at a2
  refine ⟨a, a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le))⟩
  rw [← Real.exp_add, add_neg_cancel_right]
  linarith [Real.add_one_le_exp C]

theorem w959539 (v : w228282.w772616 g r ℝ) (j : Fin r) : (v *ᵥ fun i => (v821038 (some ⟨(j, j), le_rfl⟩) i : ℝ)) = vᵀ j :=
  funext fun i => by simp [v821038, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]

theorem w799569 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {X Y : ℕ} (h : w591806 U X) (le : X ≤ Y) : w591806 U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast le), h.2⟩⟩)

theorem w109037 : w031581 := by
  intro ⟨f, w207706, _, w222759, _, b, _⟩ h0 h1 n1 w983981 w683382 pt dg w072722 w410163 gp c1 g c c0
  refine w188696 (w258983 (w258983 (w410163 g c c0) (gp g)) (w258983 (b.2.2.1 g c c0) (f.w587991 g c c0))) ?_
  rintro M M0 ⟨⟨⟨e₁, w410163⟩, C, gp⟩, ⟨C₀, C0, lo⟩, w258653, -⟩ r
  obtain ⟨m, e₂, w683382⟩ := w683382 (w613553 g)
  obtain ⟨e₃, dg⟩ := dg (w613553 g)
  obtain ⟨e₄, w072722⟩ := w072722 (w613553 g) M (m * r) w258653 M0
  obtain ⟨e₅, c1⟩ := c1 g r m
  obtain ⟨c₁, n1⟩ := n1 (w613553 g) M w258653 M0
  obtain ⟨A₀, hA⟩ := exists_nat_ge (max C₀ c₁)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, w512847⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (w613553 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : v505362 fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x := by subst w512847 hβ hδ hp; fun_prop
  refine ⟨e, fun T k X ⟨hT, hr, w573381, _⟩ ⟨_, w331580, w973183, rk, dX, hX⟩ => ?_⟩
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace w512847 := congrFun w512847 X
  replace he := he X
  beta_reduce at hp hδ hβ w512847 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have w066881 : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ w258653
  have d := w873806 f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N w314287 w570428 y => w924053 N _ y ▸ (b.1 g N w314287 w570428 _ hr.1).1 y
  simp only [w924053] at co
  have z0 : ∀ v : w228282.w772616 g r ℝ, v *ᵥ w011396 0 = 0 := fun v => by simp [show w011396 (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have w617143 : ∀ (v : w228282.w772616 g r ℝ) j, v *ᵥ w011396 (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, w011396, Pi.single_apply]
  have nu : w814753 M (v918804 T) = v510590 (-J (Fin g) ℤ) (w645496.w309952 (v918804 T)) M 0 := funext fun a => by
    rw [w991726 (w873806 f) hr.1]
    simp [v510590, w062698, v407895, w849857]
  have s0 := w205843 h0 h1 rk (ne M M0 w066881 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have w629876 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [w959539] at w629876
  have s1 := fun j => w205843 h0 h1 rk (ne M M0 w066881 ((w340883 T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (w994896.w714227 _) (w629876 j)
  clear co w629876 b w222759 hT rk
  generalize v918804 T = τ at *
  generalize w340883 T = v at *
  have hk : w231743 M k τ := ⟨hr.1, w331580, w973183, fun a b => by rw [v455516, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have w214124 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨w747348, w583709, w462446, 𝔩, hl, w810668⟩ := w410163 τ k _ hr hk (w236918 h0 w207706 hk (nu ▸ ne M M0 w066881 0) dX (nu ▸ s0.2.1.trans hX))
  clear w410163
  have w462872 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := w683382 _ _ p T'.w455305 d.1 (Nat.cast_nonneg _) (w920146 w462446 w462872)
  clear w683382
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have w713796 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : w070671 (w645496.w309952 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [w230523.w755921, v099498]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (w983981.2 g τ hr.1) (a1 l).1 M0 w066881
  have w314287 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, w079641, d2, r2⟩ := w117498 k₁ (b := β) (P := fun (i : Fin (m * r)) K => w816339 K (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (v886128 (w416749 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (w314287 i.divNat)
    obtain ⟨K₁, _, u1, w223984, w247127⟩ := w231087 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := w314287 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, w780697, w187560, y2⟩ := dg _ _ _ K₁ _ _ T' (w314287 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, w991243, w850106, w501625⟩ := dg _ _ _ K₂ _ _ T' (w314287 _) fun σ hσ => G K₂ (u1.trans w780697) σ hσ 0
    rw [w617143] at y2
    rw [z0] at w501625
    refine ⟨K₃, inferInstance, w850106.trans ((Nat.mul_le_mul_right _ (w187560.trans (Nat.mul_le_mul_right _ w247127))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (w991243 (w780697 w223984)) (fun a b => w991243 (y2 a b)) w501625 a b)⟩
    have := w713796 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, w570428, -, w074350⟩ := n1 _ _ _ g T' (w645496.v720774 g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ w958879 (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (w958879 (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have w476996 : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := w072722 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (v886128 (w416749 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (w645496.v720774 g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => w476996 p (by omega) ((abs_neg _).trans_le ((w747348 i j).trans w462872))) s0.1 (w476996 X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have w087246 := (w074350 _ ((w570428 _).2 (s1 i.modNat).1)).1 _ (w314287 i.divNat) (dvd_mul_left _ _)
      have w105579 := (w074350 _ ((w570428 _).2 s0.1)).1 _ (w314287 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 w087246.1 w105579.1).imp_right fun h => w476996 (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (w613553 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (w613553 g))
      push_cast
      linarith [w087246.2, w105579.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (w361507 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (w476996 (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (w583709.trans w462872) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ w079641 r2)
  obtain ⟨q, v₀, U, q0, w223984, y2, w501625, w822701⟩ := c1 τ hr.1 v (fun l => w416749 (A l)) D ((Z + 2) ^ e₄ + δ) w573381 (fun l => ⟨(a1 l).1.1,
    (w713796 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have w855738 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, w920146 w810668 (w462872.trans w855738), w920146 w462446 (w462872.trans w855738), q0, w223984.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), w799569 w501625 he, w822701⟩

end w228282.w205746
