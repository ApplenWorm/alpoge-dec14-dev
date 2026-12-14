import P.M26766
import P.M67869
import P.M39482
import P.M98138

section
open w403962.w864268 w403962.v227629 w403962.w730781 w403962.w732699
namespace w403962.w393261

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem w734585 {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : w882018 (Fin g) →
    k} (h : w282979 r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : w388622 r θ) :
      w227298 r (w880829 (r ^ 2) e θ) := by
  have w575353 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 w575353
  have w525842 : ∀ a (b : v892385 (Fin g) (r ^ 2)), w880829 (r ^ 2) e θ a b = w564317 e θ
    (r ^ 2 • a) (w560311 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have w269440 : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have w571971 : ∀ b : v892385 (Fin g) (r ^ 2),
    -w560311 (-b) - w560311 b ∈ w429632 (Fin g) := fun b => by
    choose f hf using w269440
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact w894262.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => w841318 h (w571971 b)
  have w753680 : ∀ a (b : v892385 (Fin g) (r ^ 2)),
    w564317 e θ (-(r ^ 2 • a)) (w560311 b) =
      u (-b) * w880829 (r ^ 2) e θ a (-b) := fun a b => by
    rw [w525842, ← hu, neg_neg, ← w316293 h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have w398963 : ∀ B : w882018 (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, w747348, w583709⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := w894262.1 (w637333 w747348)
    obtain ⟨i, h1, -⟩ := w783984 m0 hz
    obtain ⟨v, -, w573381⟩ := w841318 h h1
    have := w573381 (r ^ 2 • a)
    rw [← w525842, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (w067214 h _) w583709 this
  · obtain ⟨b, w747348, w583709⟩ :=
      hs (w560311 i - w560311 j + ∑ s, w560311 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → w882018 (Fin g) :=
      Function.update (fun _ => c) o (w560311 i - w560311 j + ∑ s,
      w560311 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using w583709
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := w929007 h w575353 h₀ cd
      (Sum.elim (fun _ => w560311 j) (Sum.elim (fun _ =>
        -w560311 i) (Sum.elim γ fun s => -w560311 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact w664965 m0 j
        · exact smul_neg (r ^ 2) (w560311 i) ▸ neg_mem
            (w664965 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (w664965 m0 i)
              (w664965 m0 j))
              (sum_mem fun s _ => w664965 m0 _))
                (w637333 w747348)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact w637333 c1
        · exact smul_neg (r ^ 2) (w560311 (l s)) ▸ neg_mem
            (w664965 m0 _))
      (by
        convert add_mem w747348 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (w560311 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, w398963]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        w316293 h,
        Pi.zero_apply, w215904 h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, w753680, ← w525842] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem w382175 (m : ℕ) (a : w882018 (Fin g)) :
    w880829 m (fun t => w244397 t) (fun a =>
      w498431 Ω (w940000 a)) a = w456002 m Ω (w940000 a) := by
  funext b
  simp only [w880829, w456002, w360844]
  congr 2
  · simp [w126535, w040172, w560311, w680086, w940000,
      dotProduct]
  · ext <;> simp [w940000, w560311, w680086]

theorem w993689 {a : w340506 (Fin g)} :
    a ∈ w872015 g ↔ ∃ l, a = w099752 l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, w677266.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (w340534 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [w099752]⟩

private theorem w235565 (h : w021954 Ω)
    {a a' : w340506 (Fin g)} {c : ℂ} (k : w456002 4 Ω a = c • w456002 4 Ω a') :
    ∃ l, a = a' + w099752 l := by
  have k₁ : ∀ x, w360844 1 ((4 : ℝ)⁻¹ • w099752 x) (w498431 Ω) ((4 : ℝ) • a) =
      c * w360844 1 ((4 : ℝ)⁻¹ • w099752 x) (w498431 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := w158364 (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show w881019 (0 : v892385 (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := w089151 1 (w680086 r) (w099752 l) (w498431 Ω)
    rw [h.w065110, w001789,
      show w680086 r + w099752 l = (4 : ℝ)⁻¹ • w099752 x by
      rw [hl, w340534, w896139, smul_add, Int.cast_natCast,
        w881204]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have w694113 : w360844 1 (w680086 r) (w498431 Ω)
      ((4 : ℝ) • a) = c * w360844 1 (w680086 r) (w498431 Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (w232323 _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, w694113, mul_left_comm]
  have k₂ : ∀ x a i, w456002 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • w099752 x) i =
      w244397 (w040172 (w680086 i) ((4 : ℝ)⁻¹ • w099752 x) : ℝ) * w244397
        (-w040172 (w099752 x) a : ℝ) *
        w360844 1 ((4 : ℝ)⁻¹ • w099752 (x + (2 : ℤ) • w881019 i)) (w498431 Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [w456002, w360844, w360844, w881204,
      w340534, w896139, ← mul_assoc, ← w928827, ← w928827]
    congr 2
    · simp only [smul_add, smul_smul, w626434, w685715,
        w478646, w844390]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, w244397 (w040172 (w099752 x) a : ℝ) • w456002 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • w099752 x) =
      (c * w244397 (w040172 (w099752 x) a' : ℝ)) • w456002 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • w099752 x) := fun x => by
    have z : ∀ t : ℝ, w244397 t * w244397 (-t : ℝ) = 1 :=
      fun t => by rw [← w928827]; simp [w922061]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (w244397 (w040172 (w680086 i)
      ((4 : ℝ)⁻¹ • w099752 x) : ℝ) * c *
      w360844 1 ((4 : ℝ)⁻¹ • w099752 (x + (2 : ℤ) • w881019 i)) (w498431 Ω)
        ((4 : ℝ) • a')) *
        (z (w040172 (w099752 x) a) - z (w040172 (w099752 x) a'))
  obtain ⟨l, hl⟩ :=
    h.w013624 ((eq_inv_smul_iff₀ (w232323 _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [w677266, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • w099752 l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, w244397 (w040172 (w099752 x) a' : ℝ) * w244397 (8 * w040172 a'
    (w099752 l) : ℝ) *
      w244397 (w040172 (w099752 x) (w099752 l) : ℝ) = c * w244397
        (w040172 (w099752 x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.w864661 even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.w023966 even_two two_ne_zero _) this)
    simp only [← w928827, w626434, w685715,
      w478646, w844390]
    congr 1
    push_cast
    ring
  have w405401 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [w677266, show ∀ y : w340506 (Fin g), w040172 0 y = 0 by
      simp [w040172], Complex.ofReal_zero, w922061,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (w244397 _),
      mul_eq_left₀ (mul_ne_zero (w232323 _) (w232323 _))] at e1
    obtain ⟨z, hz⟩ :=
      w739347 (r := w040172 (w099752 x)
      (w099752 l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [w699023, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => w405401 (0, -Pi.single i 1)
  choose q hq using fun i => w405401 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [w099752, hp, hq]

end

theorem w153325 (h : w021954 Ω) :
    w227298 2 (w456002 4 Ω) := by
  refine ⟨h.w023966 (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (w734585 (w280147 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.w023966 even_two two_ne_zero (w940000 ((2 : ℚ)⁻¹ • a)))
    rw [← w382175, w880829, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, w664965 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => w456002 4 Ω a b := fun b =>
    (h.w515119.w360844 h _).v887515.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (w573691.prod w573691).induction
    (P := fun x : w340506 _ × w340506 _ =>
    MvPolynomial.eval (Sum.elim (w456002 4 Ω x.1) (w456002 4 Ω x.2)) P =
      w456002 4 Ω (x.1 + x.2) i * w456002 4 Ω (x.1 - x.2) i' * ∏ t,
        w456002 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := w877994 hx
    obtain ⟨y, rfl⟩ := w877994 hy
    have := p2 x y
    simp only [w382175] at this
    rwa [show w940000 (x + y) = w940000 x + w940000 y by ext <;> simp [w940000],
      show w940000 (x - y) = w940000 x - w940000 y by
        ext <;> simp [w940000]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem w987837 (h : w021954 Ω) :
    ∃ Λ, (∀ a, w635763 Ω a ∈ Λ ↔ a ∈ w872015 g) ∧
    w932857 (RingHom.id ℂ) Λ (w638621 4 Ω) := by
  obtain ⟨P, hP⟩ := h.w643088
  obtain ⟨K, w456038, w475049⟩ := w946982 (n := Fin g)
  have w309973 : ∀ m, Differentiable ℂ (w638621 m Ω) := fun m => differentiableOn_univ.1
    (w377964 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (w872015 g).map (P : w340506 (Fin g) →+ Fin g → ℂ) ↔
    a ∈ w872015 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : w340506 (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, w309973 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, w456038.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, w296699 h]
    exact smul_ne_zero (inv_ne_zero (w232323 _)) (h.w023966 (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, w993689, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := w235565 h (a := a) (a' := b) (by
        rw [h.w332979, k, w296699 h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, w296699 h,
        h.w864661   (by
          decide), h.w332979, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : v892385 (Fin g) 2 → v892385 (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, w680086 (D b) = w680086 b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, w638621 2 Ω ((2 : ℂ) • z) = fun b =>
      w638621 4 Ω z (D b) := fun z => funext fun b => by
      simp only [w638621, e1, smul_smul]
      norm_num
    have d1 := ((w309973 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (w309973 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => w638621 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.w909107 (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := w475049 a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact w993689.2 ⟨l, rfl⟩⟩

end w403962.w393261

end

section
open w403962.w864268 w403962.v227629 w403962.w732699
namespace w403962.w393261

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}

theorem w682251 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : w882018 (Fin g) → k} (h : w282979 r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : w388622 r θ) :
      w227298 r (w880829 (r ^ 2) E θ) := w734585 h hr h₀ hs

end w403962.w393261

end
