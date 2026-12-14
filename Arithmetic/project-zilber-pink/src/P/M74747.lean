import P.M83870
import P.M44960

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w925767
open Matrix Module Complex w581521.L w581521.Top.U IntermediateField
open w851932 (w509195 w022064)
open w692049 (w793557)
open w933418 (w940399)
open w810138 (w478944)
open w234091.w566471 (w379915 w145824)

def w146287 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (v : w793557 p) x δ, c < p → w293723.w686899 v → v.σ ζ = ζ →
  D.w296332 x → w682062 D v x δ → ∀ x' u, (S.C D).w180751 v.σ x x' u → ∃ α, (∃ j, w940399 D D (p ^ j) α) ∧ w933418.v159054 α x = x' ∧
    ∀ d β, Nat.Coprime d p → w940399 D D d β → w933418.v159054 β x' = x → ∀ (z : w295602 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (I • v337716 x) *ᵥ z = (k : ℂ) • z → w933418.v083616 (β * α) *ᵥ z = a • z → v.ν a = v.ν p ^ k
def w408352 : Prop := ∀ (D : w063846), ∀ x ∈ D.X, ∀ δ, D.Hom D δ → δ.det ≠ 0 → w343542 δ *ᵥ x = x → (minpoly ℚ δ).Separable ∧ ∀ b ∈ w022064 δ, ‖b‖ = 1

theorem w581013.v005054 {Y Y' M M' T} (h : w581013 Y M) (h' : w581013 Y' M') (a : M ∣ T) (b : M' ∣ T) (t : 0 < T) : w581013 (Y ∪ Y') T :=
  ⟨t, fun l O σ p v i d x m => m.elim (h.2 l O σ p v i (fun e => d (e.trans a)) x) (h'.2 l O σ p v i (fun e => d (e.trans b)) x)⟩
theorem w416847 {κ : Type} {x : κ → ℂ} (h : x ≠ 0) {σ τ : w509195} (e : ∀ i j, σ (x i / x j) = τ (x i / x j)) :
    w478944 (fun i => σ (x i)) fun i => τ (x i) := by
  obtain ⟨j, a : x j ≠ 0⟩ := Function.ne_iff.1 h
  have b := (map_ne_zero τ).2 a
  exact ⟨τ (x j) / σ (x j), div_ne_zero b ((map_ne_zero σ).2 a), funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← map_div₀, e, map_div₀, div_mul_cancel₀ _ b]⟩
theorem v952775 (C C₀ c n : ℕ) (c0 : 0 < C₀) : ∃ a : ℕ, ∀ d N q E : ℕ, 0 < d → 0 < N → N ≤ C * E ^ 2 → E ≤ ((q * 2) ^ n) ^ n →
    q ≤ (⌈Real.log (C₀ * N : ℕ)⌉₊ + d + 2) ^ c → (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a := by
  refine ⟨C + ((C₀ + 1 + 1 + 1 + 1) * c + 1) * n * n * 2, fun d N q E d0 w314287 h1 h2 h3 => ?_⟩
  obtain ⟨l1, w079641⟩ := w280941 w314287
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d0
  have t := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (C₀ * N))).le
  generalize ⌈Real.log (C₀ * N : ℕ)⌉₊ = m at t h3
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 c0.ne') (Nat.cast_ne_zero.2 w314287.ne')] at t
  have w166225 := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 c0)
  have x1 : Real.log N ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have w838305 : (d : ℝ) + 2 ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x0 : 2 ≤ d * Real.log (3 * N) + 2 := by nlinarith
  generalize d * Real.log (3 * N) + 2 = X at *
  have w223984 : (q : ℝ) ≤ _ := (show (q : ℝ) ≤ (m + d + 2 : ℝ) ^ c by exact_mod_cast h3).trans (w145824 (by positivity)
    (le_trans (by linarith) (w379915 x0 (w379915 x0 (w972962 x0 C₀) x1) w838305)) c)
  have y2 : (E : ℝ) ≤ _ := (show (E : ℝ) ≤ ((q * 2 : ℝ) ^ n) ^ n by exact_mod_cast h2).trans (w145824 (by positivity)
    (w145824 (by positivity) ((mul_le_mul w223984 x0 zero_le_two (by positivity)).trans_eq (pow_succ X _).symm) n) n)
  rw [pow_add]
  exact (show (N : ℝ) ≤ C * (E : ℝ) ^ 2 by exact_mod_cast h1).trans
    (mul_le_mul (w972962 x0 C) (w145824 (by positivity) y2 2) (by positivity) (by positivity))
theorem w420102 {p : ℕ} (v : w793557 p) {k : ℤ} (h : |k| ≤ 1) {a : ℂ} (e : v.ν a = v.ν p ^ k) : v.ν (p * a) ≤ 1 := by
  have := v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)
  rw [map_mul, e, ← zpow_one_add₀ this.ne']
  exact zpow_le_one₀ this (w851932.v176317 v).le (by have := abs_le.1 h; omega)
theorem w354353 {D : w063846} (α β : w427199 D.n ℚ) (x) : w933418.v159054 (α * β) x = w933418.v159054 α (w933418.v159054 β x) :=
  (congrArg (· *ᵥ x) (w932100 α β)).trans (mulVec_mulVec _ _ _).symm
theorem w693290 {D : w063846} {α β : w427199 D.n ℚ} (h : α * β = 1) (x) : w933418.v159054 α (w933418.v159054 β x) = x :=
  (w354353 α β x).symm.trans (h ▸ (congrArg (· *ᵥ x) w261683).trans (one_mulVec x))

theorem w379913 (a2 : w810138.F.w410957) (w029795 : w810138.w645496.w206792) (f1 : w230523.w459039) (w398810 : w810138.w527224.w164138) (w517237 : w810138.w527224.w248785) (ch : E.w722121) (pl : w293723.w435401)
    (lv : F.w249175) (w924829 : F.w311857) (w109143 : w408352) (S : w911996) (fr : w146287 S) {D : w063846} (w996693 : Top.w976102 D) : w062074 S D := by
  classical
  obtain ⟨c₀, ζ, w220424, fr⟩ := fr D w996693
  obtain ⟨B, a3⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨f, w085608, w254510, w398046, w207706⟩ : ∃ f : Polynomial ℚ, f ≠ 0 ∧ I ∈ f.rootSet ℂ ∧ ζ ∈ f.rootSet ℂ ∧ (S.C D).ζ 3 ∈ f.rootSet ℂ := by
    obtain ⟨f, a, b⟩ : IsAlgebraic ℚ I := (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).isAlgebraic
    obtain ⟨⟨g, a', b'⟩, h, a'', b''⟩ := And.intro w220424 a3
    have := mul_ne_zero (mul_ne_zero a a') a''
    exact ⟨_, this, by simp only [Polynomial.mem_rootSet_of_ne this, map_mul, b, b', b'', mul_zero, zero_mul, and_self]⟩
  obtain ⟨M₀, u0⟩ := w751573 (f.rootSet_finite ℂ) (fun σ _ => w851932.v482624 σ) fun a m => ⟨f, w085608, (Polynomial.mem_rootSet.1 m).2⟩
  obtain ⟨c, two⟩ := v224196 w029795 f1 w398810 w517237 ch pl ((f.rootSet ℂ).ncard + (2 * D.n + 1) ^ D.n * D.n)
  have C0 : 0 < M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (w825663 D.L ℤ).det.natAbs) := by
    have := u0.1; have := Int.natAbs_pos.2 (w375192 D); positivity
  obtain ⟨a, nm⟩ := v952775 (D.n.factorial * (D.n + 1) ^ D.n * (w825663 D.L ℤ).det.natAbs) _ c D.n C0
  obtain ⟨b, g⟩ := w029795.2 a
  refine ⟨b, fun x k hk cm => ?_⟩
  have ex := (w924829 D _ x (w115923 (w958473 cm.1))).1
  have w807418 := Nat.find_spec ex
  have w544947 := fun N' => Nat.find_min' ex (m := N')
  generalize Nat.find ex = N at w807418 w544947
  refine ⟨N, ⟨_, w958473 cm.1, (w958473 cm.1).2.1, w807418⟩, g _ _ ?_⟩
  have w679729 : {a | ∃ σ i, v674267 x σ i = a} = (fun q : w295602 D.n ℂ × Fin D.n => q.1 q.2) ''
      (Set.range (v674267 x) ×ˢ Set.univ) := Set.ext fun a => by simp
  have w387513 := (w679632 cm).1.prod (Set.finite_univ (α := Fin D.n))
  have w225860 : (2 * D.n).factorial * (N * (w825663 D.L ℤ).det).natAbs ∣
      M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (w825663 D.L ℤ).det.natAbs) * N :=
    ⟨M₀ * (6 * c₀.factorial), by rw [Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
  obtain ⟨_, _, two⟩ := two _ _ ((f.rootSet_finite ℂ).union (w679729.symm ▸ w387513.image _ : {a | ∃ σ i, v674267 x σ i = a}.Finite))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ((congrArg Set.ncard w679729).trans_le ((Set.ncard_image_le w387513).trans
      (Set.ncard_prod.trans_le (Nat.mul_le_mul (w679632 cm).2 (by simp))))) _))
    (fun σ a m => m.imp (w851932.v482624 σ) fun ⟨ρ, i, e⟩ => ⟨ρ.trans σ, i, congrArg σ e⟩)
    (u0.v005054 (w859422 cm w807418) (((dvd_mul_right _ _).mul_right _).mul_right N) w225860 (mul_pos C0 w807418.1))
  have w821985 := subset_adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, v674267 x σ i = a})
  generalize adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, v674267 x σ i = a}) = K at *
  have w349351 : ∀ i, v337716 x i ∈ K := fun i => (congrArg (· ∈ K) (inv_mul_cancel_left₀ I_ne_zero _)).mp
    (mul_mem (inv_mem (w821985 (.inl w254510))) (w821985 (.inr ⟨.refl ℂ, i, rfl⟩)))
  have step := fun p (v : w793557 p) (h : ¬ p ∣ _ * N ∧ w851932.One v K) =>
    have t : ¬ p ∣ 6 * c₀.factorial := fun z => h.1 (((z.mul_left M₀).mul_right _).mul_right N)
    have e := (S.C D).ex 3 v.σ three_pos dvd_rfl (h.2.v062926 _ (w821985 (.inl w207706)))
    (e.1 x cm.1).imp fun x' m => And.intro (e.2 _ _ _ m.choose_spec.1 m.choose_spec.2)
      (fr p v x _ (not_le.1 fun z => t ((v.hp.1.dvd_factorial.2 z).mul_left 6)) h.2.1 (h.2.v062926 _ (w821985 (.inl w398046))) cm
        (v675756 cm w807418 v (fun z => t (z.mul_right _)) (fun z => h.1 (((Int.natCast_dvd.1 z).mul_left _).trans w225860)) K
          (w821985 (.inl w254510)) w349351 h.2).choose_spec x' _ m.choose_spec.1)
  obtain ⟨p, p', v, v', pp, h, h', e, le⟩ := two k hk.2.1
  obtain ⟨_, w391106, α, ⟨j, hα⟩, rfl, fα⟩ := step p v h
  obtain ⟨_, w012244, α', ⟨j', hα'⟩, rfl, w428608⟩ := step p' v' h'
  obtain ⟨γ, hγ, eγ⟩ := (B.sep _ w391106.2.1 _ w012244.2.1).1 (w864450 (w864450 (w203803 w391106.2.2)
    (w416847 (B.model.ne x cm.1) fun i j => e _ (hk.2.2.2 i j))) w012244.2.2)
  replace eγ : w933418.v159054 α' x = w933418.v159054 (w430843 γ) (w933418.v159054 α x) := eγ.trans (congrFun (v286093.w555126 γ) _).symm
  obtain ⟨β, hβ, w205191⟩ := w991288 hα
  obtain ⟨β', hβ', w958057⟩ := w991288 hα'
  have co := (Nat.coprime_primes v.hp.1 v'.hp.1).2 pp
  have e1 : w933418.v159054 (β' * w430843 γ) (w933418.v159054 α x) = x := by rw [w354353, ← eγ, w693290 w958057]
  have w514469 : w430843 γ⁻¹ * w430843 γ = 1 := (w619373 γ).2
  replace fα := fα _ _ (by simpa using co.symm.pow_left j') (w138600 hβ' (w463832 lv hγ)) e1
  replace w428608 := w428608 _ _ (by simpa using co.pow_left j) (w138600 hβ (w463832 lv (inv_mem hγ)))
    (by rw [w354353, eγ, w693290 w514469, w693290 w205191])
  have hη := w138600 (w138600 hβ' (w463832 lv hγ)) hα
  have w155595 : β * w430843 γ⁻¹ * α' * (β' * w430843 γ * α) = 1 := by
    rw [mul_assoc β', mul_assoc, ← mul_assoc α', mul_eq_one_comm.1 w958057, one_mul, mul_assoc, ← mul_assoc _ (w430843 γ), w514469, one_mul, w205191]
  rw [← w354353] at e1
  generalize β' * w430843 γ * α = η, β * w430843 γ⁻¹ * α' = η' at *
  obtain ⟨s, w962180⟩ := w109143 D x cm.1 η hη.2.1 (isUnit_det_of_left_inverse w155595).ne_zero e1
  have w738687 := w209710 hη.2.1 e1 (.refl ℂ)
  have ev := fun a (m : a ∈ w022064 η) => (w889202.1 m).elim fun z w => v496380 (w321284 cm.1 _) (w840330 w738687 a) w.2 w.1
  obtain ⟨A, hA⟩ := w912447.1 fun i j => (hη.2.2.choose_spec.2.2.2 i j).1
  obtain ⟨E, w465394, w926895, E2⟩ := w739387 a2 s w962180 v v' (fun a m => let ⟨u, u1, u0, k, w456038, w475049⟩ := ev a m; w420102 v w456038 (fα u k a u0 w475049 u1))
    (fun a m => by
      obtain ⟨u, u1 : w246276 ℂ η *ᵥ u = a • u, u0, k, w456038, w475049⟩ := ev a m
      have t := congrArg (w246276 ℂ η' *ᵥ ·) u1
      simp only [mulVec_mulVec, ← w675402, w155595, w568596, one_mulVec, mulVec_smul] at t
      have := w428608 u k a⁻¹ u0 w475049 ((eq_inv_smul_iff₀ (norm_ne_zero_iff.1 ((w962180 a m).trans_ne one_ne_zero))).2 t.symm)
      exact w420102 v' (k := -k) (by rwa [abs_neg]) (by rw [_root_.zpow_neg, ← this, map_inv₀, inv_inv]))
    (j := j + j') (A := (p ^ j' * p' ^ j : ℤ) • A) (Matrix.ext fun i l => by
      have : ((A i l : ℚ) : ℂ) = (((p' ^ j' * 1 * p ^ j : ℕ) * η i l : ℚ) : ℂ) := congrArg _ (congrFun₂ hA i l)
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      rw [this]; ring)
    (κ := fun a => Classical.epsilon fun k : ℤ => v.ν a = v.ν p ^ k) fun a z => wt (w321284 cm.1 (.refl ℂ)) w738687
      fun u k u0 _ u1 w780697 => zpow_right_injective₀ (v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)) (w851932.v176317 v).ne
        ((fα u k a u0 w780697 u1).symm.trans (Classical.epsilon_spec (p := fun k : ℤ => v.ν a = v.ν p ^ k) ⟨k, fα u k a u0 w780697 u1⟩))
  obtain ⟨N', n1, w570428⟩ := den cm w807418 (((v.hp.1.coprime_iff_not_dvd.2 fun z => h.1 (z.mul_left _)).mul_left
    (v'.hp.1.coprime_iff_not_dvd.2 fun z => h'.1 (z.mul_left _))).symm) w465394 (by rw [v926915, ← w758509]; exact E2)
  have := hk.2.1
  exact nm _ _ _ _ finrank_pos w807418.1 ((w544947 N' w570428).trans n1) w926895 le

theorem v790030 {D : w063846} (C : D.v410370) {k y} (h : C.w231743 k y) : ∃ η, C.v489348 k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  obtain ⟨M, M0, e⟩ := w877361 (Set.finite_range fun i => C.θ 3 y i / C.θ 3 y j) (Set.forall_mem_range.2 fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have m := fun i => mul_mem (k.natCast_mem M) (h.2.2.2 i j)
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : (k →ₐ[ℚ] ℂ) × _ => ‖q.1 ⟨_, m q.2⟩‖).bddAbove
  refine ⟨|B|, abs_nonneg B, M / C.θ 3 y j, div_ne_zero (Nat.cast_ne_zero.2 M0.ne') a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨m i, e _ ⟨i, rfl⟩, fun σ => (hB ⟨(σ.toRingHom.toRatAlgHom.comp k.val, i), rfl⟩).trans
    (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩
theorem w049868 (en : Top.w009005) (dg : Top.w705812) (cd : Top.w906669) (S : w911996) (h : ∀ D, Top.w976102 D → w062074 S D) (D : w063846) : w062074 S D := by
  obtain ⟨D', α, z, U, l, ⟨-, E, p, s, -⟩, -⟩ := en D
  obtain ⟨a, h⟩ := h D' ⟨E, p, s⟩
  obtain ⟨b, dg⟩ := dg D D' (S.C D) (S.C D') α z l
  obtain ⟨c, cd⟩ := cd D D' α z l
  refine ⟨((b + 1 + 1 + 1) * a + 1 + 1) * c, fun y k i cm => ?_⟩
  obtain ⟨η, hη⟩ := v790030 _ i
  obtain ⟨k', -, d, i', -⟩ := dg y k η i hη
  obtain ⟨N', x', n'⟩ := h _ k' i' ⟨i'.1, w791781.2 fun φ ψ => by
    have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad D'.L ℚ (ψ ∘ z) *ᵥ α *ᵥ x = 0 := fun ψ x => by
      rw [← w194913, ← w506176, mulVec_mulVec, l.w481399.1, zero_mulVec, w139163]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (w343542 α *ᵥ y + z) = α *ᵥ (ψ ∘ y) + ψ ∘ z := fun ψ => by
      rw [← w717446]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, w512220, add_mulVec, mulVec_add, mulVec_add, c, ← w949582.w059037 l.lie, w791781.1 cm.2, w791781.1 l.w481399.2, w605519, c]
    simp⟩
  obtain ⟨N, x, n⟩ := cd y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have w450000 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have x0 : (2 : ℝ) ≤ finrank ℚ k + 2 := by linarith
  have x1 := x0.trans_eq (pow_one _).symm
  have w223984 : (finrank ℚ k' : ℝ) ≤ _ := (show (finrank ℚ k' : ℝ) ≤ b * finrank ℚ k by exact_mod_cast d).trans
    ((mul_le_mul (w972962 x0 b) (le_add_of_nonneg_right zero_le_two) w450000 (by positivity)).trans_eq (pow_succ _ _).symm)
  have y2 : (N' : ℝ) ≤ _ := (show (N' : ℝ) ≤ (finrank ℚ k' + 2 : ℝ) ^ a by exact_mod_cast n').trans
    (w145824 (by positivity) (w379915 x0 w223984 x1) a)
  exact_mod_cast (show (N : ℝ) ≤ (N' + 2 : ℝ) ^ c by exact_mod_cast n).trans (w145824 (by positivity) (w379915 x0 y2 x1) c)
end w581521.w925767
