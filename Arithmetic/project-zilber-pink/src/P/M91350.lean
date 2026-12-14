import P.M84930
import P.M05837
import P.M45254

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w922160.w545025
open w581521 w399838.K MvPolynomial w581521.w964983.P w581521.w632733.K Function w891328 w891328.w027281
open w891328.w549941 (w183191 w476704)
open w909238 (w915899)
open v568754 (w403676)
open w964983 (v930430 v276258 w731612 w388141)
open v783488.w851393 (w206181)
variable {D : w063846} {M w N m b : ℕ} {Γ : Subgroup (w473129 D.n)} {u : w295602 D.n ℝ → Fin N → Fin m → ℂ} {o : Fin N}

theorem w522698 (h : w775528 D M w u Γ o) (i) : (u · o i) ∈ D.w414667 ∧ w403676 D Γ w (u · o i) :=
  ⟨h.1.1 o i, fun γ g y hy => congrFun ((h.2.2.2.1 γ (h.2.2.1 g)).1 g y hy) i⟩
theorem w381081 {η η' : w295602 D.n ℝ → Fin m → ℂ} (h : w561525.w670450 D η ∧ (∀ i, (η · i) ∈ D.w414667 ∧ w403676 D Γ w (η · i)) ∧
    ∀ φ, φ ∈ D.w414667 ∧ w403676 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = ∑ i, c i * η y i) (l : w561525.w670450 D η')
    (f : ∀ i, (η' · i) ∈ D.w414667 ∧ w403676 D Γ w (η' · i)) : w328365 D Γ w η' := by
  have k (φ) (p : φ ∈ D.w414667 ∧ w403676 D Γ w φ) : (fun y : D.X => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : D.X) => η y i) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((h.2.2 φ p).imp fun c e => funext fun y => by simp [e y y.2])
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (y : D.X) => η y i)
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (f i)))
    ((finrank_span_eq_card h.1).trans (finrank_span_eq_card l).symm).le
  refine ⟨l, f, fun φ p q => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (k φ ⟨p, q⟩))).imp fun c e y hy => ?_⟩
  exact (congrFun e ⟨y, hy⟩).symm.trans (by simp [dotProduct])
theorem w102652 {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ (LinearIndependent ℂ fun i (y : Y) => f y i) ∧
      ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, b, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem w796779 (cn : w731612) (w537118 : w388141) (lv : F.w249175) : w574885 := fun D M w d Γ le _ w899098 dim sep => by
  have w109143 : ∀ g : D.w499190 M, w323984 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, w457948, f, a, li, b⟩ := w102652 D.X (fun φ => φ ∈ D.w414667 ∧ w403676 D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.w499190 M)
  let φ : D.w499190 M ⧸ H ≃ Fin (Γ.relIndex (D.w499190 M)) := Nat.equivFinOfCardPos w899098
  let U : D.w499190 M → w295602 D.n ℝ → Fin m → ℂ := fun g y i => v276258 D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.w499190 M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.w499190 M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, w042049, w182631⟩ := sep _ (w893910 (w109143 g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.w499190 M, v276258 D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, v276258, q _ (w893910 (w109143 x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := w182631 _ (g⁻¹ * g').2 n
      rw [← w963817, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', v276258, z, zero_div] at r
      exact div_ne_zero w042049 (pow_ne_zero _ (w733844 cn (w109143 g'⁻¹) hy).1) r.symm
    · have := w476704 cn (a i).2 (δ := (g⁻¹ * g').1) e (w109143 _) (w109143 g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : w295602 D.n ℝ → Fin (Γ.relIndex (D.w499190 M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.w499190 M) q, w737117 D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := w183191 cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (w109143 γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have w097175 : ∀ γ : D.w499190 M, w737117 D w u γ.1 (φ (1 : D.w499190 M)) (φ (γ⁻¹ : D.w499190 M)) := fun γ => by
    have := mv γ (φ (1 : D.w499190 M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  have u0 : ∀ y ∈ D.X, u y (φ (1 : D.w499190 M)) = f y := fun y hy => ((u1 _ 1 y hy).2 (by
    rw [QuotientGroup.out_eq', Equiv.symm_apply_apply])).trans (funext fun i => by
      show v276258 D (1 : D.w499190 M)⁻¹.1 w (f · i) y = _
      rw [inv_one, OneMemClass.coe_one, v276258, v834731, show v930430 D 1 = 1 from L.w533388, w827375 cn hy, one_pow, div_one])
  suffices w321856 : w775528 D M w u Γ (φ (1 : D.w499190 M)) from ⟨m, w457948, u, _, w321856, w381081 ⟨li, a, b⟩ (by
    rw [w561525.w670450, show (fun i (y : D.X) => u y (φ (1 : D.w499190 M)) i) = fun i (y : D.X) => f y i from
      funext fun i => funext fun y => congrFun (u0 y y.2) i]; exact li) (w522698 w321856)⟩
  refine ⟨⟨fun q i => ((w537118 D).2.2 _ w _ (w109143 _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.w499190 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := w097175 ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.w499190 M)⁻¹ : D.w499190 M) : D.w499190 M ⧸ H) = (1 : D.w499190 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (w733844 cn (w109143 ⟨γ, hγ⟩) w350410).1) ((w097175 ⟨γ, hγ⟩ _ w350410).symm.trans (p _ w350410))
    have := QuotientGroup.eq.1 (φ.injective (inj _ w350410 e))
    rwa [inv_inv, mul_one] at this
  · have := w097175 (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

section
variable {κ μ : Type} [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] {d : ℕ}
def w982008 (Y : (κ → ℂ) → Prop) (c : w463224 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ T : Option μ → ℂ, T none = 0 → (∀ x, Y x → eval (Sum.elim x T) (w855738 c) = 0) → ∀ a, T (some a) = 0
theorem w074787 (s : Sc) [w439279 w864701 s] [w219439 s (Fintype.card κ) 2] [w219439 s d 2] {Y : (κ → ℂ) → Prop} (h : w671894 (s.v836415 0) Y) [w219439 s (Fintype.card μ) 3] :
    w671894 (s.v836415 50) (w982008 (μ := μ) (d := d) Y) := by
  have := (w673381.v376620 (s := s) h).comp
  unfold w982008
  exact w946645 s 50
end
theorem w274290 (w553143 : w470326) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (w774495 : w524132 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (w685942 : w671894 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → w463224 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, v801397 Y j N (a i)) →
      ∃ i l, i ≠ l ∧ w270133 Y j N (a i, a l)) {a : w463224 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : v801397 Y j N a ∧ w982008 Y a) :
    ∃ a', (v801397 Y j N a' ∧ w982008 Y a') ∧ v071449 (A 20 b) (w855738 a') ∧ (w270133 Y j N (a, a') ∨ w270133 Y j N (a', a)) := by
  have e0 : (w407511 w774495).v836415 0 = b := rfl
  have nn : ∀ a i, a ≤ b → w219439 (w407511 w774495) a i := fun a i h => ⟨(h.trans e0.ge).trans (w407511 w774495).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : w219439 (w407511 w774495) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨o097893 _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : w219439 (w407511 w774495) c 9 := ⟨t1.trans (o097893 _ _ _)⟩
  have l1 : Fintype.card (w463224 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := w294069 w774495 _
  have w079641 : N.factorial ^ c ≤ A 1 b := w294069 w774495 _
  have w166225 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := w294069 w774495 _
  have d0 : w671894 ((w407511 w774495).v836415 0) Y := P.w377051 w685942 e0.ge
  have d2 := P.w377051 (w795605 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (w407511 w774495) d0) (w102175 w774495 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.w377051 (w415863 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (w407511 w774495) d0) (w102175 w774495 50)
  have d3 := P.w377051 (w074787 (μ := Fin m) (d := N * (j + 1)) (w407511 w774495) d0) (w102175 w774495 50)
  obtain ⟨a', p, q, e⟩ := w553143 _ (A 1 b) _ (fun a => v801397 Y j N a ∧ w982008 Y a) (w270133 Y j N) (w774495.trans (P.w214441 1 b)) l1 w079641
    (fun _ _ _ _ e => .imp (d1 _ _ _ _ e) (d3 _ _ _ _ e)) d2 (fun a p => h a fun i => (p i).1) a g
  exact ⟨a', p, w584807 (fun i => w060607.w758391 (q (i, ())) ((w561525.w541192 9 1 b).trans_le (w561525.w599283 (by omega) b))) (w166225.trans (w561525.w599283 (by omega) b)), e⟩
variable {r j d : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {c : w463224 (Fin r ⊕ Option (Fin m)) d → ℂ} (p : ∀ y ∈ D.X, w284578 (w855738 c) j (θ y) (u y))
include p
theorem w691826 (n : w982008 (· ∈ w915899 D.X θ) c) : w561525.w670450 D (u · o) := Fintype.linearIndependent_iff.2 fun g e => n (fun a => a.elim 0 g) rfl (by
  rintro _ ⟨y, hy, s, s0, rfl⟩
  refine (p y hy s s0 0 g).trans (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
  rw [Pi.smul_apply, dotProduct_smul, show g ⬝ᵥ u y o = 0 by simpa [dotProduct] using congrFun e ⟨y, hy⟩, smul_zero, sub_zero])
theorem w803554 (w059037 : w632733.w363655) (w321856 : w775528 D M w u Γ o) (l : w561525.w670450 D (u · o)) : w982008 (· ∈ w915899 D.X θ) c := fun T z h => by
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, ch⟩ := w632733.K.ex w059037 hβ
  obtain ⟨y₀, m₀, w806244⟩ := ch.w806244 (fun q : Fin N => ∑ a, T (some a) • (u · q a)) fun q =>
    (v549765 D).sum_mem fun a _ => (v549765 D).smul_mem (w321856.1.1 q a).1 _
  obtain ⟨q, -, e⟩ := Finset.prod_eq_zero_iff.1 ((w996874 (p y₀ m₀) 0 fun a => T (some a)).symm.trans (Eq.trans
    (congrArg (fun z => eval (Sum.elim (θ y₀) z) (w855738 c)) (funext fun a => a.casesOn z.symm fun _ => rfl)) (h _ (w223984 m₀))))
  obtain ⟨γ, g, v⟩ := w321856.2.2.2.2 q
  refine Fintype.linearIndependent_iff.1 l (fun a => T (some a)) (funext fun y => ?_)
  have m := w893910 (w206181 (inv_mem g)) y.2
  have t := v _ m
  rw [← w963817, mul_inv_cancel, v834731] at t
  have := w806244 q (by simpa [dotProduct] using e) _ m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t, mul_left_comm _ (_ ^ w), ← Finset.mul_sum] at this ⊢
  rw [this, mul_zero]
omit p
attribute [local irreducible] w855738 A
theorem w212632 (cn : w731612) (w181818 : w972990) (w059037 : w632733.w363655) (sym : w190434) (w107538 : w951829) (w553143 : w470326) : w169621 := by
  intro D M k r θ _ _ _ B W j N m u Γ o b w774495 l ge w685942 w321856 w925231
  have pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, w682678 Φ x u → Injective u →
    ∀ u', w682678 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e := fun h i => ((w107538 _ _ _ _ _ _ h).2.1 i).2
  obtain ⟨c₀, g₀, p₀⟩ := v604374 W sym w321856.1 w321856.2.1
  obtain ⟨T, t1, t2⟩ := w463310.w414867 D.n b
  have w605533 := w546767 (j := j) (ν := Fin m) cn W w181818 B.model.ne @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := w274290 (Y := (· ∈ w915899 D.X θ)) w553143 w774495 l t1 w685942 w605533 ⟨g₀, w803554 p₀ w059037 w321856 w925231.1⟩
  obtain ⟨u', o', h, v⟩ := w330328 cn W w181818 B.model.ne @pm w059037 w321856 p₀ gc.1 e
  exact ⟨w855738 c, u', o', al, h, v, w381081 ⟨w925231.1, w925231.2.1, fun φ q => w925231.2.2 φ q.1 q.2⟩ (w691826 v.1 gc.2) (w522698 h)⟩

end w399838.w922160.w545025
