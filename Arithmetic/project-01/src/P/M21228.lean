import P.M86950
set_option autoImplicit false

namespace w740347.w196953
open Submodule w224615
variable {ν : w536022} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : w224615 ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
theorem w224615.w671153 : S.E n a ≤ S.E (n + 1) a := by
  induction n generalizing a with
  | zero => exact le_sup_left
  | succ n ih => exact sup_le_sup_left (map_mono ih) _
theorem w224615.v364617.w240596 (h : S.v364617 k) (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.w760416 * S.V ^ c) (l' : c ≤ a) (j : ℕ) :
    S.E n (a + j) = S.V ^ j * S.E n a := by
  have it : ∀ {n}, (∀ b ≥ a, S.E n (b + 1) = S.V * S.E n b) → ∀ j, S.E n (a + j) = S.V ^ j * S.E n a := fun s j => by
    induction j with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ j ih => rw [← add_assoc, s _ (a.le_add_right j), ih, pow_succ', mul_assoc]
  have o : ∀ b ≥ a, S.V ^ (b + 1 - (ν.κ + 1)) = S.V * S.V ^ (b - (ν.κ + 1)) := fun b u => by
    rw [Nat.succ_sub (l.trans u), pow_succ']
  refine it ?_ j
  induction n with
  | zero => exact o
  | succ n ih =>
    intro b u
    obtain ⟨i, q⟩ := Nat.exists_eq_add_of_le (show a + c ≤ b * ν.δ by nlinarith [h.two])
    have e : S.V ^ (c + ν.δ) = S.w760416 * S.V ^ c := hc.antisymm (mul_le.2 fun _ p _ r =>
      h.mul (h.w455305.2.2.1 p) r (add_comm _ _).le)
    have t := fun x g => (congrArg (S.T (b + 1) <| · * S.φ x * g) (pow_one S.lam)).symm.trans (h.w521564 b 1 x g)
    rw [E, E, Submodule.mul_sup, o b u, Nat.succ_mul, q, show a + c + i + ν.δ = a + (c + ν.δ + i) by omega, add_assoc a, it ih, it ih,
      pow_add _ _ i, e, mul_assoc S.w760416, ← pow_add, mul_assoc, w360674]
    refine congrArg _ (le_antisymm (map_le_iff_le_comap.2 (mul_le.2 ?_)) (mul_le.2 ?_))
    · rintro _ ⟨x, p, rfl⟩ g r
      exact mem_comap.2 ((t x g).symm ▸ mul_mem_mul p (mem_map_of_mem r) : S.T (b + 1) (S.lam * S.φ x * g) ∈ _)
    · rintro x p _ ⟨g, r, rfl⟩
      exact ⟨_, mul_mem_mul (mem_map_of_mem p) r, t x g⟩
theorem w066197 (h : S.v364617 k) {Δ : R} (m : Δ ∈ S.V ^ e) (z : Δ ≠ 0) (b : ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)))
    (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.w760416 * S.V ^ c) (l' : c ≤ a) :
    ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), ∀ j, S.v359527 (a + j) n e := by
  have : Module.Finite Ω (S.V ^ (e + a - (ν.κ + 1)) :) := .of_fg (FG.pow (fg_span (Set.finite_range S.x)) _)
  have u : ∀ n, (S.E n a).map (LinearMap.mulLeft Ω Δ) ≤ S.V ^ (e + a - (ν.κ + 1)) := fun n => map_le_iff_le_comap.2 (b n a l)
  obtain ⟨n, r, s⟩ : ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), S.E n a = S.E (n + 1) a := by
    by_contra! c
    have : ∀ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :) + 1, n ≤ Module.finrank Ω ((S.E n a).map (LinearMap.mulLeft Ω Δ)) :=
      fun n => n.rec (fun _ => Nat.zero_le _) fun n ih r =>
        have := Submodule.finiteDimensional_of_le (u (n + 1))
        (ih (Nat.le_of_succ_le r)).trans_lt (finrank_lt_finrank_of_lt (map_strictMono_of_injective (mul_right_injective₀ z)
          (w671153.lt_of_ne (c n (Nat.le_of_succ_le_succ r)))))
    exact Nat.not_succ_le_self _ ((this _ le_rfl).trans (finrank_mono (u _)))
  refine ⟨n, r, fun j => ⟨by omega, fun i _ => ?_, Δ, m, z, b _ _ (by omega)⟩⟩
  rw [← h.w240596 (by omega) hc (by omega), ← h.w240596 (by omega) hc (by omega), Nat.add_sub_cancel' (by nlinarith [h.two]), add_assoc,
    h.w240596 l hc l', s, ← h.w240596 l hc l']
  exact le_sup_right
end w740347.w196953
namespace w740347.w196953.N
open MvPolynomial IntermediateField Set Function Submodule w955610 Filter
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] [w682062 Ω] {Φ : w889322 ℚ Ω} {ℓ : Fin (Φ.κ + 1) → w387038 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem w892023.w743468 (g : w892023 Φ ℓ x) (fx : w935359) (nu : w435170) (w627172 : w618294) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [w682062 R] {Y : Type} [Field Y] [w682062 Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = w580876 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : w224615 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.v364617 ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x ∧
      S.w760416 = span Ω (range (v987712 Φ.F x)) := by
  obtain ⟨φ, u, u0, e⟩ := g.v054334
  obtain ⟨_, D, d, m, m1⟩ := v072991 Y g.top (g.w408590.w318804 Y g.w951349 fun k => ⟨y k, congrFun hy k⟩) g.v122109
  have w761905 : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have w747348 := N.v042171 ht (w761905.isTranscendenceBasis_iff_isAlgebraic.2 (w735673 _ ty (w237661 y)))
  have w583709 : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.v042171 ht g.v042171 using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at w583709
  have w462446 : IsTranscendenceBasis ℚ (φ ∘ z) := (w583709.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    w583709.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z w682062.fg w583709).1
  obtain ⟨⟨E', f'⟩, w271445⟩ := fx R _ _ w682062.fg w462446
  replace w271445 := w271445 z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.w951349.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.w408590.v759039 g.w951349 o))
    fun a => w675248.2 ⟨_, g.w408590.one a, rfl⟩).and (nu Ω R _ _ x (v987712 Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.w455305 R O x (fun _ => o _) (fun _ => o _) g.w951349.1).ge) (w234702 x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => w081230 (φ : R →+* R) (a / v511422 E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change w081230 _ (s • a / _) = s • w081230 _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← w914740]
    exact congrArg (fun w => w081230 (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t w682062.fg ht).1, (fx Y _ _ w682062.fg w747348).1, E, f, w271445, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ w234702 x i), c2⟩, rfl, rfl, rfl,
    congrArg (span Ω <| range ·) e⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (w627172 Ω Y R _ y a j w761905 ty fun O o => (v570682 o s).trans
      (pow_le_pow_left' ((g.w408590.v759039 g.w951349 o).trans (w471735 (Fin.cases (by rw [g.w951349.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact w198960 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @w221738 R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self w271445]
    exact LinearMap.congr_fun s _
theorem w892023.fin {Y : Type} [Field Y] [CharZero Y] [CharZero R] [Algebra Ω Y] [Algebra Y R] {q c d D t : ℕ}
    {S : w224615 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R} (g : w892023 Φ ℓ S.x) (ok : S.v364617 ℚ) (w600593 : S.w760416 = span Ω (range (v987712 Φ.F S.x)))
    {G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → w387038 Φ.M Ω} (hG : ∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) :
    ∃ a n e, S.v359527 a n e ∧ S.v359527 (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a ∧ a + 1 ≤ (Φ.M + 1) * (t + Φ.δ + 3) := by
  have hc : S.V ^ ((Φ.M + 1) * (t + Φ.δ) + Φ.δ) ≤ S.w760416 * S.V ^ ((Φ.M + 1) * (t + Φ.δ)) := fun a m => by
    obtain ⟨P, p, rfl⟩ := w675248.1 m
    rw [aeval_def, eval₂_eq']
    refine sum_mem fun α s => ?_
    rw [← Algebra.smul_def]
    refine smul_mem _ _ ?_
    have w : ∑ i, α i = (Φ.M + 1) * (t + Φ.δ) + Φ.δ :=
      (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 s (p.coeff_eq_zero n))
    obtain ⟨i, -, b⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun _ => t + Φ.δ) (g := α)
      (by rw [w, Finset.sum_const, Finset.card_fin]; exact Nat.le_add_right _ _)
    obtain ⟨r, b⟩ := Nat.exists_eq_add_of_le b
    have u := g.w951349.1 _ (hG i).1
    rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), b] at w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), b, pow_add, u, Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun l _ => ?_
    rw [map_mul, mul_comm (aeval _ (G i l)), mul_assoc, mul_assoc]
    have v := fun j r => S.V.pow_mem_pow (subset_span (mem_range_self j)) r
    exact Submodule.mul_mem_mul (w600593.ge (subset_span ⟨l, rfl⟩)) (ok.mul (w675248.2 ⟨_, (hG i).2 l, rfl⟩) (ok.mul (v i r)
      (w196953.v459462 fun j => v j _) le_rfl) (Nat.le_of_add_le_add_right (b := Φ.δ) (Eq.le (.trans (by ring) w))))
  have k : Φ.κ + 1 ≤ Φ.M + 1 := by
    have := trdeg_le_of_surjective (Ideal.Quotient.mkₐ Ω Φ.I) (Ideal.Quotient.mkₐ_surjective Ω Φ.I)
    rw [Φ.dim, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at this
    exact_mod_cast this
  obtain ⟨e, Δ, m, z, b⟩ := ok.den
  obtain ⟨n, -, f⟩ := w066197 (a := (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1)) ok m z b (Nat.le_add_left _ _) hc (Nat.le_add_right _ _)
  exact ⟨_, n, e, f 0, f 1, (ok.w240596 (Nat.le_add_left _ _) hc (Nat.le_add_right _ _) 1).trans (congrArg (· * _) (pow_one _)),
    show (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1) + 1 ≤ _ by rw [mul_add _ _ 3]; omega⟩
open Matrix
theorem w239165 (fx : w935359) (mv : w042696) (nu : w435170) (w627172 : w618294) (w407692 : w307622) : w858682.w884680 := by
  intro Ω _ _ Φ t₀ G₀ hG
  have : w682062 Ω := { fg := Φ.top ▸ IntermediateField.fg_adjoin_of_finite (finite_range _), reg := Φ.reg }
  obtain ⟨R, _, _, ℓ, x, g⟩ := w358310 Φ
  have := w510753 g.top g.v675756
  obtain ⟨q, t, ht, w320200⟩ : ∃ q, ∃ t : Fin q → Ω, IsTranscendenceBasis ℚ t ∧ range t ⊆ range Φ.b := by
    have := w735673 (Algebra.adjoin ℚ (range Φ.b)) Φ.top (w237661 _)
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range Φ.b)
    have := ((finite_range _).subset a).fintype
    exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin s).symm).2 b, range_subset_iff.2 fun i => a (Subtype.coe_prop _)⟩
  obtain ⟨Y, _, _, _, _, y, hy, ty⟩ : ∃ (Y : Type) (_ : Field Y) (_ : Algebra Ω Y) (_ : Algebra Y R) (_ : IsScalarTower Ω Y R)
      (y : Fin Φ.κ → Y), algebraMap Y R ∘ y = w580876 ℓ x ∧ adjoin Ω (range y) = ⊤ := ⟨_, _, _, _, inferInstance, w333897 Ω (w580876 ℓ x)⟩
  have := w510753 ty fun c h => by
    obtain ⟨d, e⟩ := IntermediateField.mem_bot.1 (g.v675756 _ (h.algebraMap (A := R)))
    exact IntermediateField.mem_bot.2 ⟨d, (algebraMap Y R).injective ((IsScalarTower.algebraMap_apply Ω Y R d).symm.trans e)⟩
  obtain ⟨c, d, D, S, ok, rfl, rfl, rfl, w600593⟩ := g.w743468 fx nu w627172 ht hy ty
  obtain ⟨a, n, e, w085608, f1, em, w354588⟩ := g.fin ok w600593 hG
  have qs : q ≤ Φ.s := by
    choose f hf using range_subset_iff.1 w320200
    simpa using Fintype.card_le_of_injective f fun i j r => ht.1.injective ((hf i).symm.trans (r ▸ hf j))
  obtain ⟨Δ, -, z, del⟩ := w085608.del
  have o : ∀ a, 1 ∈ S.E n a := fun a => S.w225458 (one_le.1 (one_le_pow_of_one_le' g.v122109 _))
  obtain ⟨A, G, hA⟩ := g.v179057 (fun i => S.E n (a + i)) z (o _) em del
  refine ⟨A, fun i => a + i, fun i => (Nat.add_le_add_left i.is_le a).trans w354588, fun i m ν => ?_⟩
  by_cases ex : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (z : Fin m → _ → K), w997872 Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤
  swap
  · exact ⟨1, by simp, fun L _ _ _ _ _ _ _ w _ h _ => let ⟨_, z, _, p⟩ := g.w715738 h; absurd ⟨_, _, _, z, p⟩ ex⟩
  obtain ⟨K, _, _, w, p, w731930⟩ := ex
  have := w510753 w731930 fun c => g.w408590.v675756 p w731930
  choose ι hι using fun i => g.hom (p.1 i) (p.v122109 i)
  obtain ⟨-, w399631, w514551⟩ := w406037 g.w951349.1 ν
  have s0 : 0 < Φ.δ ^ ν := pow_pos (by have := Φ.two; omega) ν
  obtain ⟨k, hk⟩ := (nu Ω R _ _ S.x _ _ s0 (fun O o => (w514551 O (fun _ => o _) fun _ => o _).ge) fun j => w399631 (subset_span ⟨j, rfl⟩)).exists
  obtain ⟨E, fr⟩ := (fx K _ (S.Z ι) w682062.fg (by
    convert v042171 ht (p.2.isTranscendenceBasis_iff_isAlgebraic.2 (g.w408590.v784864 p.1 w731930)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun r => show ι r.1 (algebraMap Y R (S.y r.2)) = w580876 ℓ (w r.1) r.2 by
      rw [← hι, w338570, ← hy]; rfl))).1
  obtain ⟨M, sp, hM⟩ := w407692 _ (a + i) n e Ω Y R S ok ((Fin.forall_fin_two (p := fun i : Fin 2 => S.v359527 (a + i) n e)).2 ⟨w085608, f1⟩ i) K m ι _
    ((v987712 Φ.F)^[ν] S.x) _ k _ Φ.b ⟨E, fr⟩ s0 (le_antisymm (by rw [pow_add]; exact mul_le_mul_left w399631 _) hk) w320200
    fun O o b => (w514551 O (fun c => IsScalarTower.algebraMap_apply ℚ Ω R c ▸ o c) b).ge
  have ne : M.Nonempty := nonempty_iff_ne_empty.2 fun t => by
    have : 1 ≤ span Ω M := sp.symm ▸ Finset.one_le_prod' fun r _ => Submodule.one_le.2 (Submodule.mem_map.2 ⟨1, o _, map_one (ι r)⟩)
    rw [t, span_empty, Submodule.one_le, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨C, C0, hC⟩ := w554289 (Ω := Ω) (fun J : Fin m → Fin (A.r i) => ∏ r, ι r (G i (J r))) ne (by rw [sp, ← w970647, (hA i).1])
  refine ⟨C, C0, fun L _ _ _ _ n' D' y' v cr h hy' => ?_⟩
  obtain ⟨u, w', hu, p', w035625⟩ := g.w715738 h
  generalize adjoin Ω (range (uncurry v)) = F at u w' hu p' w035625 hy' ⊢
  obtain ⟨ψ, hψ⟩ := w468310 w731930 (g.w408590.w805378 p p')
  have ev : ∀ r, v r = (u r : L) • ((F.val.comp ψ).comp (ι r) ∘ S.x) := fun r => (hu r).2.trans (_root_.funext fun j =>
    congrArg (fun a : F => (u r : L) * a) ((hψ (r, j)).symm.trans (congrArg ψ (congrFun (hι r) j).symm)))
  have sj : ∀ b : F, ∃ c, ψ c = b := fun b => (adjoin_le_iff (T := ψ.fieldRange)).2 (range_subset_iff.2 fun s => ⟨_, hψ s⟩)
    (w035625.ge (IntermediateField.mem_top (x := b)))
  obtain ⟨j, w271445, hj⟩ := mv K L _ (F.val.comp ψ).toRingHom _ E n' D' y' fr cr fun r =>
    (sj ⟨y' r, hy' r⟩).imp fun _ e => congrArg Subtype.val e
  have w450000 : (∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    mul_ne_zero (pow_ne_zero _ (hu r).1) ((map_ne_zero _).2 ((map_ne_zero _).2 z))
  refine ⟨F.val ((ψ j * ∏ r, u r ^ (a + i)) / ∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)), by rw [coe_val]; exact SetLike.coe_mem _,
    (map_ne_zero _).2 (div_ne_zero
    (mul_ne_zero ((map_ne_zero _).2 w271445) (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hu r).1)) w450000), fun J O U w085426 => ?_⟩
  obtain ⟨w702372, u', r', E', fr', w269440, le⟩ := hj O U w085426
  have key := move _ O ((hM _ (hC J) _ u' r' E' fr' w269440).trans_le (mul_le_mul_left (pow_le_pow_right' (le_max_left _ _)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right qs 1))) _)) (c := fun r => (u r : L)) fun r t => (hu r).1 (Subtype.ext t)
  have e1 : (C.map (algebraMap Ω L) *ᵥ w401430 (A.P i) v) J =
      F.val ((∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) * ψ (∑ J', C J J' • ∏ r, ι r (G i (J' r)))) := by
    simp only [mulVec, dotProduct, w401430, ev, w387345 (A.hom i _), w468006, (hA i).2, map_sum, map_prod, map_mul, map_pow, Finset.mul_sum,
      Algebra.smul_def (C J _), AlgHom.commutes, Finset.prod_mul_distrib, map_apply, AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans ((congrArg _ (mul_left_comm _ _ _)).trans (mul_assoc _ _ _).symm)
  generalize ∑ J', C J J' • ∏ r, ι r (G i (J' r)) = γ at key e1
  have e2 := fun r => (congrArg (v987712 Φ.F)^[ν] (ev r)).trans (w529002 _ _ ν)
  beta_reduce
  simp only [e2]
  rw [e1, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ w450000, show algebraMap Ω L ∘ Φ.b = (F.val.comp ψ).toRingHom ∘ algebraMap Ω K ∘ Φ.b from
    _root_.funext fun s => ((F.val.comp ψ).commutes _).symm]
  refine lt_of_le_of_lt ((pow_le_pow_left' ?_ _).trans_eq (mul_pow _ _ _)) (mul_lt_mul_of_pos_left key
    (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 w702372)) _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left le (O.valuation (F.val (ψ γ) * ∏ r, (u r : L) ^ (a + i)))).trans_eq ?_) <;>
    simp only [← map_mul O.valuation] <;> congr 1 <;> simp <;> ring
end w740347.w196953.N
open w740347.w196953 in
theorem w858682.w139207.w301740 : w858682.w884680 := N.w239165 w474649 move w814753 w220956
  (w813686 w023119 (w740347.w196953.v343061 w023119 w683317 w219048) v762676 v144078 w537204 w595857 (w124419 w537204) (v748064 w537204 w595857) (val w537204 w595857 w023119 w683317 w219048) v036057 w555825)
