import P.M29571

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w056784.w023567
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval pderiv)
open w299695 (w524132 w731930)
open w810138.w250134 (w418758)
open w228282.w642562 (w870640 w892880 w317680 v974390 v720774)
open w228282.w642562.w231710
open w056784.H (w558988 v337716)

def w563048 {ι : Type} (y : ℂ → ι → ℂ) (Y : ℕ) (h : ℂ → ℂ) : Prop := ∃ f, w943200 Y f ∧ ∀ s, aeval (y s) f = h s
namespace w563048
variable {ι τ : Type} {y : ℂ → ι → ℂ} {w : ℂ → τ → ℂ} {Y Y' : ℕ} {h h' : ℂ → ℂ}
theorem mono (a : w563048 y Y h) (l : Y ≤ Y') : w563048 y Y' h := let ⟨f, p, e⟩ := a; ⟨f, w943200.mono p l, e⟩
theorem congr (a : w563048 y Y h) (l : ∀ s, h s = h' s) : w563048 y Y h' := funext l ▸ a
theorem w876644 (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℤ} (p : w943200 Y f) : w563048 y Y fun s => aeval (w s) f := by
  choose e he using hw
  exact ⟨_, w100780 p e, fun s => by
    rw [MvPolynomial.aeval_rename]; exact congrArg (aeval · f) (funext fun i => he i s)⟩
theorem v910903 (hw : ∃ j, ∀ s, y s j = h s) : w563048 y 1 h :=
  let ⟨j, e⟩ := hw; ⟨_, w418758.mono (w418758.X j) le_rfl (by norm_num), fun s => (MvPolynomial.aeval_X _ _).trans (e s)⟩
theorem int {n : ℤ} (l : n.natAbs ≤ 2 ^ Y) : w563048 y Y fun _ => n :=
  ⟨_, w418758.mono (w418758.C n) (Nat.zero_le _) (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast l), fun s => by simp⟩
theorem w318804 {n : ℤ} (l : n.natAbs ≤ Y) : w563048 y Y fun _ => n := int (l.trans Nat.lt_two_pow_self.le)
theorem v224196 : w563048 y Y fun _ => 2 ^ Y := (int (n := 2 ^ Y) (by simp)).congr fun _ => by simp
theorem mul (a : w563048 y Y h) (b : w563048 y Y' h') : w563048 y (Y + Y') fun s => h s * h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, w418758.mono (w418758.mul p q) le_rfl (pow_add _ _ _).ge, fun s => by rw [map_mul, e, e']⟩
theorem v121055 (a : w563048 y Y h) (b : w563048 y Y h') : w563048 y (Y + 1) fun s => h s - h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, w418758.mono (w418758.v121055 p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_sub, e, e']⟩
theorem v078602 (t : Finset τ) {F : τ → ℂ → ℂ} (a : ∀ i, w563048 y Y (F i)) : w563048 y (t.card + Y) fun s => ∑ i ∈ t, F i s := by
  choose f p e using a
  refine ⟨_, w418758.mono (w418758.v078602 t fun i _ => p i) (Nat.le_add_left _ _) ?_, fun s => by simp only [map_sum, e]⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
theorem v728589 (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℚ} (p : w558988 Y f) :
    w563048 y (2 * Y) fun s => 2 ^ Y * aeval (w s) f := by
  obtain ⟨P, e, p⟩ := p
  refine (w876644 hw (f := P) (w418758.mono p (by omega) (by rw [pow_mul]; norm_num))).congr fun s => ?_
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, e, map_mul, map_pow, map_ofNat]

variable [Fintype ι]
theorem w211683 {v : ι → ℂ} (hy : ∀ j, HasDerivAt (y · j) (v j) 0) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (w269440 (y 0) v f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, w396567]; exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add, w493598]; exact a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, w837436, w724294, MvPolynomial.aeval_X]
    exact (a.fun_mul (hy j)).congr_deriv (by ring)
theorem v233583 {k : w870640} {z v : ι → k} (a : w563048 y Y h) (w573381 : v ∈ w040741 Y z) (h0 : ∀ j, y 0 j = z j ∧ HasDerivAt (y · j) (v j) 0)
    {d : ℂ} (e : h =ᶠ[𝓝 0] h') (e0 : h' 0 = 0) (e1 : HasDerivAt h' d 0) : d = 0 := by
  obtain ⟨f, p, q⟩ := a
  have m := w632286 (z := z) (v := v) (algebraMap k ℂ) f
  have w253539 : algebraMap k ℂ ∘ z = y 0 := funext fun j => (h0 j).1.symm
  rw [w253539, q, e.eq_of_nhds, e0, map_eq_zero] at m
  have c := w211683 (fun j => (h0 j).2) f
  rw [funext q] at c
  exact ((e1.congr_of_eventuallyEq e).unique c).trans (m.2.symm.trans (by rw [w573381 f p m.1, map_zero]))
end w563048

theorem w754803 (a b : ℂ) : a + 0 * b = a ∧ HasDerivAt (fun s : ℂ => a + s * b) b 0 :=
  ⟨by rw [zero_mul, add_zero], (hasDerivAt_mul_const b).const_add a⟩
theorem w025305 {a Y : ℕ} (h : w524132 Y) (l : a ≤ 99 * Y) : a ≤ w731930 9 Y :=
  (l.trans (Nat.mul_le_mul_right _ (le_trans (by norm_num) h))).trans
    ((w299695.v032406 h).trans (w299695.w249048 (a := 1) (by norm_num) Y))

namespace w632472
variable {g r M N : ℕ} {k : w870640} {X α ι : Type} [Fintype X] [Fintype α] {D : w632472 g r M k X α} {δ : D.w648101 → k} {Δ : w300491 (g + r)}
namespace v364617
theorem w456981 (ok : D.v364617 N) : Fintype.card D.w648101 ≤ N ∧ Fintype.card (w529675 g M) ≤ N ∧ Fintype.card (w570889 r) ≤ N :=
  have a : Fintype.card D.w648101 ≤ N := by have := ok.card; omega
  ⟨a, (Fintype.card_le_of_injective (fun b => ((D.c₀, .inl (none, b)) : D.w648101)) fun _ _ h => by simpa using h).trans a,
    (Fintype.card_le_of_injective (fun o => ((D.c₀, .inl (o, D.c₀.1 none)) : D.w648101)) fun _ _ h => by simpa using h).trans a⟩
theorem w286277 (ok : D.v364617 N) (c : w217210 M D.T) (o : w570889 r) : w317680 M (v918804 D.T) (c.1 o) (w226452 D.T o) ≠ 0 :=
  left_ne_zero_of_mul (w210605 ok.mem.1 o (c.1 o) ▸ c.2 o)
theorem w734224 (ok : D.v364617 N) (c : w217210 M D.T) (o : w570889 r) (b : w529675 g M) :
    (D.x (c, .inl (o, b)) : ℂ) = w317680 M (v918804 D.T) b (w226452 D.T o) / w317680 M (v918804 D.T) (c.1 o) (w226452 D.T o) := by
  rw [ok.x, w902116, Sum.elim_inl, w210605 ok.mem.1, w210605 ok.mem.1, mul_div_mul_right _ _ (w994896.w714227 _)]
theorem v588512 (ok : D.v364617 N) (c : w217210 M D.T) (χ : X) : (D.x (c, .inr χ) : ℂ) ≠ 0 :=
  (ok.x c _).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o))
theorem w846634 (ok : D.v364617 N) (t : D.w599387 δ Δ) (o : w570889 r) (b : w529675 g M) :
    (D.w131897 δ (o, b) : ℂ) = v974390 M (v918804 D.T) (D.c₀.1 none) 0 (w226452 Δ o) b :=
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    congrArg ((D.A o b c : ℂ) * ·) ((t.2.2 D.c₀).1 (o, c)))).trans (ok.A o _ b).symm
theorem w500458 (ok : D.v364617 N) (p q : w529675 g M → k) : (fun i => ((w500984 D.ζ D.u p q i : k) : ℂ)) =
    w500984 (w642562.w882505 M) (v455516 M (D.c₀.1 none) (v918804 D.T)) (fun c => p c) fun c => q c := by
  rw [← ok.ζ, ← funext ok.u]
  exact w721746 (fun a : k => (a : ℂ)) (fun _ => rfl) _ _ _ _
theorem w324956 (ok : D.v364617 N) (t : D.w599387 δ Δ) {y : ℂ → ι → ℂ} (h1 : ∀ i, ∃ j, ∀ s, y s j = D.v760515 i) (h2 : ∀ p, ∃ j, ∀ s, y s j = D.w131897 δ p)
    (o : w570889 r) (c b : w529675 g M) {z : ℂ → Fin g → ℂ} (h3 : ∀ e, ∃ j, ∀ s, y s j = w317680 M (v918804 D.T) e (z s) / w317680 M (v918804 D.T) c (z s)) :
    ∃ h, w563048 y (3 * N + 1) h ∧ ∀ s, w317680 M (v918804 D.T) c (z s) ≠ 0 → h s = 2 ^ N * v974390 M (v918804 D.T) c (z s) (w226452 Δ o) b := by
  have a : ∀ i, ∃ j, ∀ s, y s j = w500984 (w642562.w882505 M) (v455516 M (D.c₀.1 none) (v918804 D.T)) 0 0 i := fun i =>
    (h1 (.inr i)).imp fun _ h s => (h s).trans (congrFun (ok.w500458 0 0) i)
  have a' : ∀ i, ∃ j, ∀ s, y s j = w500984 (w642562.w882505 M) (v455516 M (D.c₀.1 none) (v918804 D.T)) 0
      (fun e => w317680 M (v918804 D.T) e (z s) / w317680 M (v918804 D.T) c (z s)) i := by
    rintro (_ | ⟨i, e⟩)
    · exact a none
    · fin_cases i
      exacts [a (some (0, e)), a (some (1, e)), a (some (2, e)), h3 e]
  refine ⟨_, (w563048.v078602 Finset.univ fun e => (w563048.v728589 a' ((ok.sq c).2 b e)).mul (w563048.v910903 (h2 (o, e)))).mono
    (by have := ok.w456981.2.1; rw [Finset.card_univ]; omega), fun s hs => ?_⟩
  simp only [(ok.w636601 c _ (w226452 Δ o) hs).1 b, ok.w846634 t, Finset.mul_sum, mul_assoc]
end v364617
end w632472

theorem w614640 : w344126 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ γ' _ κ' Y δ Δ φ hN _ hδ t hκ' hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.w648101 → k, ψ = fun j => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2 := ⟨_, rfl⟩
  rw [← hψ]
  refine w920107.2 fun f sf w085608 => ?_
  let y : ℂ → γ' ⊕ D.w648101 ⊕ D.Φ → ℂ := fun s => Sum.elim (v337716 κ') (Sum.elim (v337716 D.x) fun j => D.w511031 δ j + s * φ j)
  have w220534 : ∀ a ∈ Set.range κ ∪ Set.range (D.w131897 δ), ∃ j, ∀ s, y s j = a := fun a ha =>
    let ⟨i, e⟩ := hκ' ha
    ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have G : ∀ j, w563048 y (3 * N + 2) fun s => 2 ^ N * (δ j + s * ψ j) := by
    rintro ⟨c, ⟨o, b⟩ | χ⟩
    · obtain ⟨h, a1, a2⟩ := ok.w324956 t (fun i => w220534 _ (.inl (hκ ⟨i, rfl⟩))) (fun p => w220534 _ (.inr ⟨p, rfl⟩)) o (c.1 o) b
        (z := fun _ => w226452 D.T o) fun e => ⟨.inr (.inl (c, .inl (o, e))), fun _ => ok.w734224 c o e⟩
      refine (a1.mono (Nat.le_succ _)).congr fun s => ?_
      rw [a2 s (ok.w286277 c o), (t.2.2 c).1, show (ψ (c, .inl (o, b)) : ℂ) = 0 by rw [hψ]; rfl, mul_zero, add_zero]
    · refine (((w563048.v224196 (Y := N)).mul ((w563048.v910903 (y := y) ⟨.inr (.inl (c, .inr χ)), fun _ => rfl⟩).mul
        (w563048.v910903 ⟨.inr (.inr (c, χ)), fun _ => rfl⟩))).mono (by omega)).congr fun s => ?_
      rw [hψ]
      change 2 ^ N * ((D.x (c, .inr χ) : ℂ) * ((D.x (c, .inr χ) : ℂ)⁻¹ * δ (c, .inr χ) + s * φ (c, χ))) =
        2 ^ N * (_ + s * ((D.x (c, .inr χ) : ℂ) * φ (c, χ)))
      rw [mul_add (D.x (c, .inr χ) : ℂ), mul_inv_cancel_left₀ (ok.v588512 c χ), mul_left_comm _ s]
  have P : ∀ j, w563048 y (Y + Y) fun _ => aeval (v337716 (Sum.elim κ D.x)) (pderiv (.inr j) f) := fun j =>
    w563048.w876644 (w := fun _ => v337716 (Sum.elim κ D.x)) (Sum.rec (fun i => w220534 _ (.inl ⟨i, rfl⟩)) fun j => ⟨.inr (.inl j), fun _ => rfl⟩)
      (w418758.mono ((w250134.w172155.w042049 _ _ _ _ _).1 sf) (Nat.le_add_right _ _) (pow_add _ _ _).ge)
  have e : ∀ v : D.w648101 → k, ∑ j, (v j : ℂ) * aeval (v337716 (Sum.elim κ D.x)) (pderiv (.inr j) f) =
      algebraMap k ℂ (w269440 (Sum.elim κ D.x) (Sum.elim 0 v) f) := fun v => by
    rw [(w632286 _ f).2, w269440, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset γ)) fun _ _ => zero_mul _,
      zero_add]
    rfl
  have e0 := e δ
  rw [w920107.1 hδ f sf w085608, map_zero] at e0
  have K := ((w563048.v078602 Finset.univ fun j => (G j).mul (P j)).mono (w025305 (ok.w641148.mono hN)
    ((Nat.add_le_add_right ok.w456981.1 _).trans (by have : 65536 ≤ N := ok.w641148; omega)))).v233583 (w920107.1 hφ) (by
      rintro (i | j | j)
      exacts [⟨rfl, hasDerivAt_const _ _⟩, ⟨rfl, hasDerivAt_const _ _⟩, w754803 _ _])
    (h' := fun s => 2 ^ N * 0 + s * (2 ^ N * algebraMap k ℂ (w269440 (Sum.elim κ D.x) (Sum.elim 0 ψ) f))) (.of_forall fun s => by
      beta_reduce
      rw [← e ψ, ← e0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) ((w754803 _ _).1.trans (mul_zero _)) (w754803 _ _).2
  exact (map_eq_zero _).1 ((mul_eq_zero.1 K).resolve_left (pow_ne_zero _ two_ne_zero))

theorem w428814 : w104943 := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ δ Δ φ t hκ' hφ
  classical
  have τ : v918804 D.T ∈ w499241 g := ok.mem.2
  have w774495 : 65536 ≤ N := ok.w641148
  have w752463 := ok.w456981.2.2
  have z0 : ∀ o, w226452 D.T o + (0 : ℂ) • w226452 Δ o = w226452 D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ (c : w217210 M D.T) o, w317680 M (v918804 D.T) (c.1 o) (w226452 D.T o + (0 : ℂ) • w226452 Δ o) ≠ 0 := fun c o => (z0 o).symm ▸ ok.w286277 c o
  let y : ℂ → γ ⊕ D.w648101 ⊕ D.Φ → ℂ := fun s => Sum.elim (v337716 κ) (Sum.elim (fun j => j.2.elim (fun p =>
    w317680 M (v918804 D.T) p.2 (w226452 D.T p.1 + s • w226452 Δ p.1) / w317680 M (v918804 D.T) (j.1.1 p.1) (w226452 D.T p.1 + s • w226452 Δ p.1))
      fun _ => D.x j + s * δ j) fun j => D.w511031 δ j + s * φ j)
  have w220534 : ∀ a ∈ Set.range κ, ∃ j, ∀ s, y s j = a := fun a ⟨i, e⟩ => ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have K : ∀ {Y h h' d}, w563048 y Y h → Y ≤ 99 * N → h =ᶠ[𝓝 0] h' → h' 0 = 0 → HasDerivAt h' d 0 → d = 0 := fun a l =>
    (a.mono (w025305 ok.w641148 l)).v233583 (w920107.1 hφ) (by
      rintro (i | ⟨c, ⟨o, b⟩ | χ⟩ | j)
      · exact ⟨rfl, hasDerivAt_const _ _⟩
      · refine ⟨Eq.trans ?_ (ok.w734224 c o b).symm, (w764824 τ _ _ (n0 c o) b).congr_deriv ?_⟩
        · simp only [y, Sum.elim_inr, Sum.elim_inl, z0]
        · rw [z0]; exact ((t.2.2 c).1 (o, b)).symm
      · exact w754803 _ _
      · exact w754803 _ _)
  have V : ∀ j, w563048 y 1 fun s => D.w511031 δ j + s * φ j := fun j => w563048.v910903 ⟨.inr (.inr j), fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w217210 M D.T → X → ℂ, ∀ c χ,
    ψ c χ = φ (c, χ) - ∑ o, D.e χ o * v720774 M (v918804 D.T) (c.1 o) (w226452 D.T o) (w226452 Δ o) := ⟨_, fun _ _ => rfl⟩
  have a : ∀ c χ, ψ c χ = ψ D.c₀ χ := fun c χ => by
    choose h a1 a2 using fun o => ok.w324956 t (fun i => w220534 _ (hκ ⟨i, rfl⟩)) (fun p => w220534 _ (hκ' ⟨p, rfl⟩)) o (D.c₀.1 o) (c.1 o)
      (z := fun s => w226452 D.T o + s • w226452 Δ o) fun e => ⟨.inr (.inl (D.c₀, .inl (o, e))), fun _ => rfl⟩
    have w456038 := K ((((w563048.v224196 (Y := N)).mul ((V (c, χ)).v121055 (V (D.c₀, χ)))).mono (show _ ≤ 9 * N by omega)).v121055
      ((w563048.v078602 Finset.univ fun o => (w563048.w318804 ((ok.e χ).2 o)).mul
        ((w563048.v910903 (y := y) ⟨.inr (.inl (c, .inl (o, D.c₀.1 o))), fun _ => rfl⟩).mul (a1 o))).mono
        (by rw [Finset.card_univ]; omega))) (by omega)
      (h' := fun s => 2 ^ N * (D.w511031 δ (c, χ) + s * φ (c, χ) - (D.w511031 δ (D.c₀, χ) + s * φ (D.c₀, χ)) - ∑ o, D.e χ o *
        (w544176 M (v918804 D.T) (c.1 o) (w226452 D.T o) (w226452 Δ o) s - w544176 M (v918804 D.T) (D.c₀.1 o) (w226452 D.T o) (w226452 Δ o) s)))
      ((eventually_all.2 fun o => (w584159 τ _ (w226452 Δ o) (ok.w286277 D.c₀ o)).and (w584159 τ _ (w226452 Δ o) (ok.w286277 c o))).mono
        fun s hs => by
          beta_reduce
          rw [mul_sub _ _ (Finset.sum _ _), Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
          rw [a2 o s (hs o).1, ← w004481 τ _ _ (hs o).1 (hs o).2, inv_div]
          simp only [y, Sum.elim_inr, Sum.elim_inl]
          ring)
      (by simp only [(t.2.2 _).2, w169090, zero_mul, add_zero, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_right_eq_sub,
        sub_self, mul_zero, Finset.sum_const_zero])
      ((((w754803 _ _).2.fun_sub (w754803 _ _).2).fun_sub (HasDerivAt.fun_sum fun o _ =>
        ((w702348 τ _ _ (n0 c o)).fun_sub (w702348 τ _ _ (n0 D.c₀ o))).const_mul _)).const_mul _)
    have w475049 := (mul_eq_zero.1 w456038).resolve_left (pow_ne_zero _ two_ne_zero)
    simp only [z0, mul_sub, Finset.sum_sub_distrib] at w475049
    rw [hψ, hψ]
    linear_combination w475049
  obtain ⟨n, m, b, n1, w570428, w074350⟩ := ok.cons
  have w871141 : m.card ≤ N := m.card_le_univ.trans ((Fintype.card_le_of_injective _ (Option.some_injective _)).trans w752463)
  have lin : ∀ χ (u : w570889 r → ℂ), n * ∑ o, D.e χ o * u o = ∑ μ ∈ m, D.e χ (some μ) * ∑ o, D.e (b μ) o * u o := fun χ u => by
    simp only [Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, w074350, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have c : ∀ χ, n * ψ D.c₀ χ = ∑ μ ∈ m, D.e χ (some μ) * ψ D.c₀ (b μ) := fun χ => by
    have w456038 := K ((((w563048.w318804 w570428).mul (V (D.c₀, χ))).mono (show _ ≤ 9 * N by omega)).v121055
      ((w563048.v078602 m fun μ => (w563048.w318804 ((ok.e χ).2 (some μ))).mul (V (D.c₀, b μ))).mono (by omega))) (by omega) .rfl
      (by simp only [(t.2.2 _).2, zero_mul, add_zero, lin, sub_self])
      (((w754803 _ _).2.const_mul _).fun_sub (HasDerivAt.fun_sum fun μ _ => (w754803 _ _).2.const_mul _))
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, lin, sub_eq_zero.1 w456038]
  have nn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n1
  obtain ⟨S, s1, s2⟩ := w165010 (fun o : w570889 r => o.elim 0 fun μ =>
    if μ ∈ m then ψ D.c₀ (b μ) / n / (2 * Real.pi * I) / 2 else 0) rfl
  refine ⟨S, s1, fun c' χ => ?_⟩
  have e1 : ∑ o, D.e χ o * (2 * Real.pi * I * (2 * v385319 S o)) = ψ c' χ := by
    rw [a, Fintype.sum_option, ← mul_div_cancel_left₀ (ψ D.c₀ χ) nn, c, Finset.sum_div]
    simp only [s2, Option.elim, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_div_cancel₀ _ two_pi_I_ne_zero, mul_div_assoc]
  have e2 : (D.v413562 δ φ c' χ : ℂ) = φ (c', χ) - ∑ o, D.e χ o *
      (v720774 M (v918804 D.T) (c'.1 o) (w226452 D.T o) (w226452 Δ o) - v720774 M (v918804 D.T) (D.c₀.1 none) 0 (w226452 Δ o)) := by
    refine congrArg ((φ (c', χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
    rw [map_mul, map_intCast, (ok.w636601 _ _ (w226452 Δ o) (ok.w286277 c' o)).2, ← funext (ok.w846634 t o), ← funext (ok.w734224 c' o),
      ← ok.w500458, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp only [e2, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, hψ]
  ring

end w056784.w023567
