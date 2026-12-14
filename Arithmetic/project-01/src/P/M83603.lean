import P.M52004
import P.M29784
import P.M02552
import P.M62452
import P.M06525
import P.M63081

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K w123946 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}
namespace w407663

section
open MvPolynomial w136695

theorem w236427 {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : w811617 (Fin g) → k} (h : w702885 r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : w359708 r θ) : w462184 r (w972854 (r ^ 2) e θ) := by
  have w575353 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 w575353
  have w525842 : ∀ a (b : w529675 (Fin g) (r ^ 2)), w972854 (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (w837989 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have w269440 : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have w571971 : ∀ b : w529675 (Fin g) (r ^ 2), -w837989 (-b) - w837989 b ∈ w829584 (Fin g) := fun b => by
    choose f hf using w269440
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact w230604.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => w962024 h (w571971 b)
  have w753680 : ∀ a (b : w529675 (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (w837989 b) =
      u (-b) * w972854 (r ^ 2) e θ a (-b) := fun a b => by
    rw [w525842, ← hu, neg_neg, ← w651700 h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have w398963 : ∀ B : w811617 (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, w747348, w583709⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := w230604.1 (w681868 w747348)
    obtain ⟨i, h1, -⟩ := w924620 m0 hz
    obtain ⟨v, -, w573381⟩ := w962024 h h1
    have := w573381 (r ^ 2 • a)
    rw [← w525842, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (w506093 h _) w583709 this
  · obtain ⟨b, w747348, w583709⟩ := hs (w837989 i - w837989 j + ∑ s, w837989 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → w811617 (Fin g) := Function.update (fun _ => c) o (w837989 i - w837989 j + ∑ s, w837989 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using w583709
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := w404077 h w575353 h₀ cd
      (Sum.elim (fun _ => w837989 j) (Sum.elim (fun _ => -w837989 i) (Sum.elim γ fun s => -w837989 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact w454351 m0 j
        · exact smul_neg (r ^ 2) (w837989 i) ▸ neg_mem (w454351 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (w454351 m0 i) (w454351 m0 j))
              (sum_mem fun s _ => w454351 m0 _)) (w681868 w747348)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact w681868 c1
        · exact smul_neg (r ^ 2) (w837989 (l s)) ▸ neg_mem (w454351 m0 _))
      (by
        convert add_mem w747348 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (w837989 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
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
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, w651700 h,
        Pi.zero_apply, v105993 h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, w753680, ← w525842] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open w561525

theorem w689758 (m : ℕ) (a : w811617 (Fin g)) :
    w972854 m (fun t => ex t) (fun a => w385834 Ω (v382633 a)) a = v821038 m Ω (v382633 a) := by
  funext b
  simp only [w972854, w242173.K.v821038, v159054]
  congr 2
  · simp [w419095, sym, w837989, v749107, v382633, dotProduct]
  · ext <;> simp [v382633, w837989, v749107]

theorem w803498 {a : V (Fin g)} : a ∈ w433119 g ↔ ∃ l, a = w502884 l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, w488219.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (w240570 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [w502884]⟩

theorem inj (h : w421579 Ω) {a a' : V (Fin g)} {c : ℂ} (k : v821038 4 Ω a = c • v821038 4 Ω a') :
    ∃ l, a = a' + w502884 l := by
  have k₁ : ∀ x, v159054 1 ((4 : ℝ)⁻¹ • w502884 x) (w385834 Ω) ((4 : ℝ) • a) =
      c * v159054 1 ((4 : ℝ)⁻¹ • w502884 x) (w385834 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := v040221 (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show w561525.up (0 : w529675 (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := w883849 1 (v749107 r) (w502884 l) (w385834 Ω)
    rw [h.w518426, w006831, show v749107 r + w502884 l = (4 : ℝ)⁻¹ • w502884 x by
      rw [hl, w240570, w586524, smul_add, Int.cast_natCast, w971033]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have w694113 : v159054 1 (v749107 r) (w385834 Ω) ((4 : ℝ) • a) = c * v159054 1 (v749107 r) (w385834 Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (w714227 _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, w694113, mul_left_comm]
  have k₂ : ∀ x a i, v821038 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • w502884 x) i =
      ex (sym (v749107 i) ((4 : ℝ)⁻¹ • w502884 x) : ℝ) * ex (-sym (w502884 x) a : ℝ) *
        v159054 1 ((4 : ℝ)⁻¹ • w502884 (x + (2 : ℤ) • w561525.up i)) (w385834 Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [w242173.K.v821038, v159054, v159054, w971033, w240570, w586524, ← mul_assoc, ← w958366, ← w958366]
    congr 2
    · simp only [smul_add, smul_smul, w728276, w668331, w370283, w542873]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (w502884 x) a : ℝ) • v821038 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • w502884 x) =
      (c * ex (sym (w502884 x) a' : ℝ)) • v821038 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • w502884 x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← w958366]; simp [w287139]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (v749107 i) ((4 : ℝ)⁻¹ • w502884 x) : ℝ) * c *
      v159054 1 ((4 : ℝ)⁻¹ • w502884 (x + (2 : ℤ) • w561525.up i)) (w385834 Ω) ((4 : ℝ) • a')) *
        (z (sym (w502884 x) a) - z (sym (w502884 x) a'))
  obtain ⟨l, hl⟩ := h.v803332 ((eq_inv_smul_iff₀ (w714227 _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [w488219, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • w502884 l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (w502884 x) a' : ℝ) * ex (8 * sym a' (w502884 l) : ℝ) *
      ex (sym (w502884 x) (w502884 l) : ℝ) = c * ex (sym (w502884 x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.w520184 even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.w937067 even_two two_ne_zero _) this)
    simp only [← w958366, w728276, w668331, w370283, w542873]
    congr 1
    push_cast
    ring
  have w405401 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [w488219, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, w287139,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (w714227 _) (w714227 _))] at e1
    obtain ⟨z, hz⟩ := w431108 (r := sym (w502884 x) (w502884 l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [w319795, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => w405401 (0, -Pi.single i 1)
  choose q hq using fun i => w405401 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [w502884, hp, hq]

end w407663

open w407663

theorem w993465 (h : w421579 Ω) : w462184 2 (v821038 4 Ω) := by
  refine ⟨h.w937067 (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (w236427 (w603196 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.w937067 even_two two_ne_zero (v382633 ((2 : ℚ)⁻¹ • a)))
    rw [← w689758, w972854, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, w136695.w454351 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => v821038 4 Ω a b := fun b =>
    (h.w499379.v159054 h _).v887515.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (w602049.prod w602049).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (v821038 4 Ω x.1) (v821038 4 Ω x.2)) P =
      v821038 4 Ω (x.1 + x.2) i * v821038 4 Ω (x.1 - x.2) i' * ∏ t, v821038 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := w663529.w831424 hx
    obtain ⟨y, rfl⟩ := w663529.w831424 hy
    have := p2 x y
    simp only [w689758] at this
    rwa [show v382633 (x + y) = v382633 x + v382633 y by ext <;> simp [v382633],
      show v382633 (x - y) = v382633 x - v382633 y by ext <;> simp [v382633]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem w532184 (h : w421579 Ω) : ∃ Λ, (∀ a, w443008 Ω a ∈ Λ ↔ a ∈ w433119 g) ∧
    w457959 (RingHom.id ℂ) Λ (w619250 4 Ω) := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨K, w456038, w475049⟩ := w843989 (n := Fin g)
  have w309973 : ∀ m, Differentiable ℂ (w619250 m Ω) := fun m => differentiableOn_univ.1
    (w706034 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (w433119 g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ w433119 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, w309973 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, w456038.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, w784247 h]
    exact smul_ne_zero (inv_ne_zero (w384488 _)) (h.w937067 (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, w803498, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.w176660, k, w784247 h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, w784247 h, h.w520184 (by decide), h.w176660, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : w529675 (Fin g) 2 → w529675 (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, v749107 (D b) = v749107 b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, w619250 2 Ω ((2 : ℂ) • z) = fun b => w619250 4 Ω z (D b) := fun z => funext fun b => by
      simp only [w619250, e1, smul_smul]
      norm_num
    have d1 := ((w309973 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (w309973 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => w619250 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.w768222 (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := w475049 a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact w803498.2 ⟨l, rfl⟩⟩

end w239205.T
