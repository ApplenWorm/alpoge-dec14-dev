import P.M36181
import P.M45567
import P.M68413
import P.M79974
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix Complex w174642.B w581521.v568754 Filter Topology Metric
open w810138 (v460876 w300491 w613553 w529675 w467740 w238469 w499241 w040329 v886128 toR toC w073643 den w131941 w814753 w456816 w006465 w478944)
open w810138.w047994 (w293067 w343131 w628060 w842521)
open w581521.w964983 (v930430)
variable {g : ℕ}
section
variable {D : w063846} {b : Fin D.n → v460876 g ℤ} {π : w300491 g → w295602 D.n ℝ} (h : w558391 D b π)
include h
theorem w558391.w564403 : ∃ (F : w300491 g → w196953 D.L D.y₀) (p q : ℕ), 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧ (∀ i j, ∃ (φ : v460876 g ℂ →ₗ[ℂ] ℂ) (s : w300491 g), ∀ τ,
    F τ i j = φ (w665339 τ s)) ∧ ∀ τ ∈ w499241 g, w012146 D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : w467740 g) (γ : w473129 D.n), w534253 b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, v930430 D γ * of (F τ) = of (F (w810138.v089970 β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, w750049⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S w750049
  obtain ⟨l, hl⟩ := (v153280 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.w843041)
  let cg : w300491 g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, w837989⟩ : ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ a : w300491 g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, ⟨one_pos, le_rfl⟩, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      have rk : Module.finrank ℂ S ≤ (m + 1) * (m + 1) := S.finrank_le.trans_eq (by rw [Module.finrank_matrix]; simp)
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, ⟨mul_pos two_pos Module.finrank_pos, by omega⟩,
        w277898 (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, v153280 ℂ b ((of fun i j => l (w665339 τ (B j)) i) *ᵥ x) = w665339 τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.w246833 (w783613 τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (v153280 ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have w382937 : ∀ {A A' : Matrix (Fin D.n) (Fin (w293545 D.L D.y₀)) ℂ}, (∀ x, v153280 ℂ b (A *ᵥ x) = v153280 ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.w843041 (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (w665339 τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, w382937 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), w382937 fun x => v745273 (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, w810138.w047994.w842521]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, w837989 _ (((w810138.w465531 g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (w810138.w040329 τ) = (2 : ℂ) • v153280 ℂ b fun i => π τ i := by
      rw [h.w040329 τ t, ← map_smul, ← map_smul]
      exact (w230028 ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, w174642.w370419.w085627, h.w059037, smul_mulVec, map_smul, k, ← w466870 t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (w316243 τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => v153280 ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, w921866 β t]
    rfl
variable {t : w295602 D.n ℝ → w300491 g} (ht : ∀ τ ∈ w499241 g, t (π τ) = τ)
include ht
theorem w558391.w079850 (fr : w640954) (w357546 : w174642.w846000) : (∀ y, D.w676963 y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ v568754.w457948 D, ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ τ ∈ w499241 g, H (π τ) ≠ 0 ∧
      ∀ (β : w467740 g) (γ : w473129 D.n), w534253 b β.1 γ.1 →
        H (π (w810138.v089970 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.w825404 (v930430 D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.w564403
  obtain ⟨B, T, d, _, -, w464246, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ w499241 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ w499241 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have w506766 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact w641725 (R := w301269 _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have w277076 : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((w464246 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (w506766 _)
    have d2 := w277076.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact w473002 fun _ _ => mul_mem (w605324 _) (w755863 fun _ _ => w473002 fun _ _ => mul_mem (w605324 _) (w641725 w605324 (h.w536605 ht fr w357546) _ _))
  · obtain ⟨u, u1, w780697⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, w247127, w187560⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (w810138.w047994.w893910 w810138.w465531 β m), ← w780697, ← mul_pow, ← mul_pow, w187560, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (v930430 D γ * v795964 D B (π τ) :) = (E * (v930430 D γ * v795964 D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [w247127]; exact (Matrix.mul_assoc _ _ _).symm : _ = v930430 D γ * v795964 D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))
end
theorem v498322 {L : ℕ} (w763331 : 0 < L) {H : Subgroup (w467740 g)} (h : ∀ δ : w467740 g, w810138.w217070 L δ.1 1 → δ ∈ H) : H.index ≤ (L ^ (g + g)) ^ (g + g) := by
  have : NeZero L := ⟨w763331.ne'⟩
  refine (Nat.card_le_card_of_injective (β := w613553 g → w613553 g → ZMod L) (fun q : w467740 g ⧸ H => w293067 L q.out.1) fun a b e => ?_).trans_eq (by simp)
  refine (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.2 (h _ (w343131.2 ?_))).trans (QuotientGroup.out_eq' b))
  rw [Submonoid.coe_mul, map_mul, ← show w293067 L a.out.1 = w293067 L b.out.1 from e, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]
  rfl
open w399838 w399838.w693945 in
theorem w812188 (a2 : w810138.v011509) (lc : w810138.w025473) (w367541 : w810138.w468798.w153466) (w871141 : w810138.w468798.w964836) (w357546 : w174642.w846000) (fr : w640954) (lv : w581521.F.w249175) : w837530.H.w541595 := by
  intro g D ρ π s N 𝒯 R w900349 w894543 w277002 w011638 w105562 _
  classical
  obtain ⟨b, rfl, h⟩ := w326895 s
  have l1 := w810138.w550940
  have w079641 := w810138.w465531
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 w900349
  have w080042 : R * (R * R) ≤ A 1 R := (pow_three R).ge.trans (w857491 w277002 (j := 0) le_rfl (w220534 w277002 (by decide)))
  have r2 : g + g ≤ w060607.w857491 R := by nlinarith [w060607.v032406 R]
  have w575353 : 65536 ≤ R := w277002
  have w570428 : N ^ 2 ≤ R * R := (pow_two N).trans_le (Nat.mul_le_mul w105562 w105562)
  obtain ⟨w841755, w886459⟩ := w926680.T.w560319 g N 𝒯 w900349
  obtain ⟨e, e0, w779527, w841755⟩ : ∃ e, 0 < e ∧ e ≤ A 2 R ∧ ∀ (δ : w467740 g) (z : ℂ), ∀ τ ∈ w499241 g, δ ∈ w006465 g N →
      w814753 N (w810138.v089970 δ.1 τ) = z • w814753 N τ → z ^ (2 * e) = (den δ.1 τ).det ^ e :=
    ⟨_, mul_pos (mul_pos (by decide) (pow_pos w900349.1 2)) (Nat.factorial_pos _), v665522 w277002 ((Nat.mul_le_mul (by omega) w570428).trans w080042)
      ((w060607.w414567 _).trans ((w060607.w369498 (le_trans (by simp) (w060607.v049081 (a := N) (b := g + g) (by have := w060607.w962675 R; omega)
        (by omega)))).trans (w060607.w461592 (k := 3) w277002))), w841755⟩
  have w899098 := (v498322 (mul_pos two_pos (pow_pos w900349.1 2)) w886459).trans (w857491 w277002 (w857491 w277002 ((Nat.mul_le_mul (by omega) w570428).trans w080042)
    (r2.trans (w060607.w461592 (k := 1) w277002))) (up (r2.trans (w060607.w461592 (k := 1) w277002))))
  replace lc := lc g N 𝒯 w900349
  obtain ⟨w314287, -, _, c', _, -, -, -, -, -, B⟩ := w900349
  obtain ⟨t, ht⟩ : ∃ t : w295602 D.n ℝ → w300491 g, ∀ τ ∈ w499241 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : w295602 D.n ℝ → Prop}, (∀ τ ∈ w499241 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, ⟨q0, w837989⟩, h2⟩ := h.w079850 ht fr w357546
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : w467740 g →* w473129 D.n, (∀ β, w323984 D.L D.y₀ (Φ β)) ∧ ∀ β, w534253 b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.w508400 w079641
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).v584265 h.inj (w842521 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (w006465 g N).map Φ ≤ D.w499190 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, w138662.2 (((f2 β).v040221 N).v584265 (w' := w293067 N β⁻¹.1) (h.w271788 w314287)
      (by rw [← map_mul, w842521, map_one]) fun x => ?_)⟩
    rcases B.w602365 β u with a | a <;> rw [w343131.1 (w628060 (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => w814753 N (t y) i) ∈ v568754.w457948 D := fun i => h.w457948 ht fr w357546 (f := fun τ => w814753 N τ i) (B.w499379 i)
    (v805736.w182246.w935430 w367541 w871141 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ w499241 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  have w510753 : ∀ M, D.w499190 M ≤ Φ.range := fun M γ u =>
    let ⟨β, a⟩ := h.w217802 w079641 l1 (v905798 lv u); ⟨β, Units.ext ((f2 β).v584265 h.inj (w842521 _) a)⟩
  have nz := (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (w006465 g N))).index_ne_zero
  have w110838 := (Subgroup.index_antitone (Subgroup.le_comap_map Φ (w006465 g N))).trans w899098
  rw [Subgroup.index_comap] at nz w110838
  refine ⟨(w006465 g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ⟨le.trans (Subgroup.closure_mono fun _ a =>
      ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 w894543).trans (a.2 i j)⟩),
      Nat.pos_of_ne_zero fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (w510753 3) z),
      (Subgroup.relIndex_le_of_le_right (w510753 3) nz).trans w110838⟩,
    le_trans (by rw [hr]; exact le_of_eq (by ring)) (v665522 w277002 w779527 (up (w837989.trans (le_trans (by nlinarith [Nat.mul_le_mul w011638 w011638]) w080042)))), ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, w314287, w894543, ⟨le, ⟨fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (w510753 N) z)⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (w755863 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    have w := w841755 β z τ m u a
    beta_reduce
    rw [← h.v089970 w079641 (f2 β) m, ht τ m, ht _ (w810138.w047994.w893910 w079641 β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := w382937 (n0 τ m)
    have a' : ∀ i, w814753 N τ' i * (H (π τ') ^ (p * e) * w814753 N τ' c ^ r) = w814753 N τ i * (z * (H (π τ) ^ (p * e) * w814753 N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, w321856, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have w586492 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (v477196 w586492 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 w586492))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.v089970 w079641 (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := w382937 (n0 _ o.2)
    exact im y a (w738718 B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      w082320 a (h.w536605 ht fr w357546 i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (w972899 (f := fun r => w814753 N (t (y r))) (fun x => H (y x) ^ (p * e) * w814753 N (t (y x)) c ^ r) (fun i => w082320 a (nm i).1)
        (((w082320 a h1.1).pow _).mul ((w082320 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [w321856] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.w344779 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → w529675 g N => H y ^ (p * e) * ∏ l, w814753 N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * w810138.w344779 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, w810138.w344779]
    obtain ⟨l, hl⟩ := (v153280 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.w843041)
    have pc : ContinuousOn π (w499241 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (w040329 x)
        rw [h.w040329 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, w456038, w475049, w303567⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (w456038 v), w475049.image_of_continuousOn (pc.mono w456038), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := w303567 S u x v (w022064 r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := w382937 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → w529675 g N => H (π x) ^ (p * e) * ∏ l, w814753 N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (w814753 N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (w810138.w344779 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖w814753 N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.v089970 w079641 (f2 β) (w456038 v')⟩
end w581521.w234091.w236753
