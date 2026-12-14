import P.M26471
import P.M10589
import P.M59743
import P.M76347

set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
theorem _root_.w399838.w476069.w317477 : w982008 (w534253 · 3) w460411 rfl := fun n l H σ R₀ hR sz => ⟨_, w399838.w476069.v743440 σ sz (w399838.w476069.w794091 hR), Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.w113447 le_rfl ok.v791575
  have γ' := σ.w113447 le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (w439268 A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.v233583 hS nd hs ((γ.w546453 hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => w124579 _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.v233583 hS nd hs (γ'.w040839 hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩
theorem _root_.w399838.w476069.rel : w982008 (w534253 · 3) w243048 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, c0, c1, c2⟩ := w815227 σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.v791575
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨w749008 γ'.two, fun g h => ⟨γ'.w667625 h, w740360 γ.two h, (γ'.w086024 h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.w843118 hi, (σ.w224517 i).imp fun _ a => a.1, fun ν u a => w382173 ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.v473848 hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (w439268 A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, w124579 _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.w255345 hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.v122109 γ'.tow161820 (γ'.w255345 d)⟩
theorem _root_.w399838.w476069.v081207 : w982008 (w534253 · 4) w250134 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, c0, -, c2⟩ := w815227 σ sz hT.1
  obtain ⟨V, v0, hV⟩ := σ.w094945
  have w915672 := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, w399838.w476069.w563938 σ sz hT.1 ‹_› hV, c0.trans_le w915672, fun _ R _ A ok => ?_⟩
  have γ := c2 _ w915672 _ ok.v791575
  have γ' := c2 _ w915672 _ ok.unit'
  refine ⟨fun g hg => w838960 (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((w749008 γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, w823203⟩ := w296321 b
    refine ⟨t, b, _, mul_mem (w676317 (Ψ := Set.univ) hi trivial (mul_mem (w740360 γ.two (w202949 (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, w056392 t1, mul_assoc, mul_assoc, ← mul_assoc t', w823203, one_mul]
  obtain ⟨t, h, rfl⟩ := (w286868 A).ge ht
  refine (w439268 A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := w358790 ha
    obtain ⟨b, rfl⟩ := w358790 hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [w943659, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← w679642, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.w857491 ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← w571527]; exact mul_mem c d)
      (by simp [w555103.w857491]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [w679642]; exact γ.w268164 (Ψ := Set.univ) d trivial trivial _
end w581521.w476069
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open v011509 (v174850 w189449 w112899 w682062)
theorem _root_.w399838.w476069.w641148 : w982008 (w534253 · 3) w710439 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, c0, c1⟩ := w790953 σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.w641148 h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.w765248 a b c.1 e⟩, fun _ => γ.w497964 δ⟩
theorem _root_.w399838.w476069.v905798 : w982008 (w534253 · 7) w781405 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c1, _, c0, h1⟩ := w790953 σ sz hT.1
  obtain ⟨c2, _, h2⟩ := w841065 σ sz hT.1
  have := σ.w998848.to_subtype
  choose D D' hD using fun w : {w | w858046 H w} => w818715 σ sz hT.1 w.2
  obtain ⟨c, e0, e1, e2, w694113⟩ : ∃ c, c ≤ w534253 R₀ 7 ∧ c1 ≤ c ∧ c2 ≤ c ∧ w534253 R₀ 6 ≤ c :=
    ⟨w534253 R₀ 6, by omega, by omega, by omega, le_rfl⟩
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨((Set.toFinite {w : {w | w858046 H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : w427199 n k, w897359 H w.1 g g'}).image fun w => D w c w694113).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c w694113 a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [v081207, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : w427199 n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = v081207 r d * k := fun d k => by
    rw [v081207, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, w749008 γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c w694113 a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.w667625 b).1, s.hm.mul (γ.w667625 b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, w247127, s, s', s1, s2⟩ := (γ.map φ).w610807 (δ.map φ) (h2 c e2 _ u) (w791900 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, w247127⟩ c w694113 ⟨_, _, u, _, _, s1⟩ R r hr
  have w456038 := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.v308409 t.inv).mul h.2) (v011509.w962140 (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (w897359.v584265 (δ.map φ) w247127.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, w247127⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, w456038, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', w747348, w583709, -⟩ := γ.w086024 b
  have w475049 := mul_mem w456038 w747348
  rw [mul_assoc, mul_assoc, w583709, mul_one] at w475049
  have w303567 := (γ.map φ).w362006 (δ.map φ) (w558780 φ γ.two w475049) (w026570 φ ((t.mon.v308409 t.inv).mul (hD _ c w694113 a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.w464368 (v011509.w546576 σ) w303567 fun z p =>
    ⟨(σ.w026641 w303567).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (w247127.2.2 _)))⟩) y)
  rfl
end w581521.w476069
namespace w581521.w476069.v011509
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
theorem _root_.w399838.w476069.w948444 : w982008 (w534253 · 4) w879561 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  classical
  obtain ⟨c, _, hc⟩ := w737895 σ sz hT.1
  refine ⟨c + n ^ n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.w948444 (w546576 σ) (w546576 σ) hg
    exact ⟨u, a, s, w247045.N γ.tow161820 b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.w049119 a
    obtain ⟨w747348, _, w583709, -⟩ := γ.w049119 b
    exact γ.w118672 (w165530 γ.tow161820 a1) (by simpa only [map_zero] using a2.w133764 0) w747348 w583709 p q e
  · obtain ⟨r, r1, r2⟩ := γ.v302180 (Λ := Λ) (hc _ (by omega) _ ok.v791575).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact w247045.N γ.tow161820 (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.w049119 hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩
theorem _root_.w399838.w476069.w451289 : w982008 (w534253 · 4) w776871 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, hc⟩ := w737895 σ sz hT.1
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.v791575
  exact ⟨γ'.int hg, γ'.w451289 (w546576 σ) hg⟩
theorem _root_.w399838.w476069.v983668 : w982008 (w534253 · 4) w741524 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, hc⟩ := w737895 σ sz hT.1
  obtain ⟨c1, _, h1⟩ : ∃ c1 ≤ n, ∀ a, (H.wt a ⬝ᵥ 1).natAbs ≤ c1 := ⟨n, le_rfl, fun a => (w399838.w476069.w161048 σ a).1.le⟩
  refine ⟨c + c1 + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, w456038, a3, rfl⟩ := γ'.w451289 (w546576 σ) hg
  obtain ⟨t', w747348, w583709⟩ := w296321 a2
  obtain ⟨u1, w462446, w810668⟩ := w793776 w747348 a1
  obtain ⟨v, w623347, w355749⟩ := w340419 γ w462446
  obtain ⟨k', w331617, w709898⟩ := w086024 γ a3
  obtain ⟨w780697, c2, w915672⟩ := w793776 hη w462446
  have e1 : t' * (u * t * w456038) = u1 * w456038 := by rw [← mul_assoc, ← mul_assoc, w810668, mul_assoc u1, mul_eq_one_comm.1 w583709, mul_one]
  have e2 : v * w780697 * η = w456038 * k * k' := by
    rw [mul_assoc, ← w915672, ← mul_one u1, ← w709898, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, w527531 hη w747348, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 w355749, one_mul]
  obtain ⟨z, w617143, w020316⟩ := w340419 γ (γ'.w883604 (mul_mem w623347 c2) hη (e2 ▸ w740360 γ'.two (mul_mem (mul_mem a3 hk) w331617))).1
  obtain ⟨e, -, rfl⟩ := w468405.1 hη
  have p1 := γ'.w202496 hd h w623347 w617143 (by
    rw [← mul_one (z * v * _), ← w355749, ← mul_assoc, mul_assoc _ _ u1, w915672, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 w020316, one_mul])
  obtain ⟨v', p2, w042049⟩ := w340419 γ p1
  have pi := w082909 (H := H) 1 δ
  have w694113 : H.w857491 1 δ * t' * (u * t * w456038) = v' * H.w857491 1 δ * w456038 := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.w857491 1 δ * u1), ← mul_eq_one_comm.1 w042049, mul_assoc v', mul_assoc _ (H.w857491 (-1) δ),
      ← mul_assoc (H.w857491 (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 w355749, mul_one]
  have q : ∀ {A B : w427199 n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.w857491 ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := w138027 (w138027 (w740360 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.w857491 ν δ) fun s t => by
      rw [Matrix.smul_apply, w555103.w857491, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact w910959 hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (w740360 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (w821735 1 δ) w747348, fun i j => ?_⟩
  rw [w694113, inv_eq_right_inv (w962140 (w962140 (mul_eq_one_comm.1 w042049) pi) w709898), ← mul_assoc k']
  exact ⟨q 1 h1 (w828747 p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) w331617 (w828747 p1) i j⟩
end w581521.w476069.v011509
namespace w581521.w476069.v011509
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open IsLocalRing
theorem _root_.w399838.w476069.w165622 {n l : ℕ} {H : w555103 n l} (σ : Std H) {R₀ : ℕ} (hR : w399838.w524132 R₀) (sz : Sc R₀ H.L) : ∃ c₀ ≤ 2 * w534253 R₀ 3, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → w112899 H R ∧ ∀ Λ, w213321 H R Λ := by
  obtain ⟨c1, _, h1⟩ := w737895 σ sz (w399838.w476069.w794091 hR)
  obtain ⟨c2, _ : c2 ≤ w534253 R₀ 3, -, h2⟩ := w399838.w476069.w641148 n l H σ R₀ hR sz
  refine ⟨c1 + c2, by omega, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (w035940 (w414567 (by omega) u)) ν g ⟨?_, w165530 γ.tow161820 hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := w086024 γ.tow161820 hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
open w399838.w476069 (w165622)
theorem _root_.w399838.w476069.w133764 : w982008 (w534253 · 4) w800042 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, hc⟩ := w165622 σ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  obtain ⟨ν, p, k, q, r⟩ := γ'.w686410 (w145921 d) hg
  obtain ⟨k', q', e⟩ := w086024 γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', w456038, w087246, r1⟩ => γ'.w470124 (w145921 d) (b Λ) p p' (mul_mem q w087246) (r.trans (mul_assoc k w456038 _ ▸ w007812.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this
theorem _root_.w399838.w476069.w221819 : w982008 (w534253 · 4) w744272 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  classical
  obtain ⟨c, _, hc⟩ := w165622 σ hR sz
  refine ⟨c + n ^ n * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  obtain ⟨ρ, τ⟩ := v762676 O.toSubring
  obtain ⟨s, nd, -, hs⟩ := w566256 (H := H) (v836415 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.v302180 (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, w302158⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [w302158]
  have w321856 : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let w720778 : (Fin n → ℕ) → Type := fun e => ∀ i, w765278 O ϖ ρ (e i)
  have w010438 : ∀ e, Nat.card (w720778 e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [w506784 d τ, hq]
  haveI w953869 : ∀ e, Finite (w720778 e) := fun e => Nat.finite_of_card_ne_zero (by rw [w010438]; positivity)
  let cs : w427199 n K → Set (w427199 n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let w652736 : w720778 e → Set (w427199 n K) := fun ξ => cs (H.w857491 ν ϖ * F H s fun i => (ξ i).1)
  let ψ : w720778 e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, w720778 (e - Pi.single p.2.1 1)) → Set (w427199 n K) := Sum.elim w652736 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.w857491 ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (w427199 n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.w857491 ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := w036939 γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.v382616 r1 r2 ν p
    obtain ⟨a, a1, a2, a3, w560602, w531508⟩ := γ'.v022429 (w145921 d).mem (w145921 d).v885041 (w145921 d).v964276 (b Λ) τ nd hs hu hy
    have w142267 : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← w321856 (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, w674330, w399631, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, w142267 i⟩, trivial, ((w156161 γ).2 w531508).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 w674330⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((w156161 γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← w321856 (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 w674330); have := w674330.2; omega)]
        exact w560602 i w399631
      · rw [Pi.single_eq_of_ne z]; exact w142267 j
    · rw [map_mul, mul_assoc]; exact w531508.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : w720778 e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => w692628 τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← w010438, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn w652736 (fun ξ _ => hS ▸ ⟨_, w255173 (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      w808477 (w123341 ((hs i).1 p)) ((hs i).1 p).1 (by rw [w321856 (e1 i p)]; exact (ξ i).2.2), congrArg cs (w770310 _ _ _ _)⟩) (fun ξ _ w005195 _ f => ?_) fin
    have := ((w156161 γ).1 f).mul (H.w857491 (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (w082909 ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (w779880 γ nd hs τ γ'.tow161820 (z0 w005195) (z0 ξ) (fun i => (w005195 i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, w010438] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (w720778 (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [w010438, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem _root_.w399838.w476069.w361913 : w982008 (w534253 · 5) w008321 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _ : c ≤ w534253 R₀ 4, -, h⟩ := w399838.w476069.w221819 n l H σ R₀ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ⟨b, w747348, w583709⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, w042049⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem w747348 (natCast_mem _ _), by
    rw [← w583709, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (w042049.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)
end w581521.w476069.v011509
namespace w581521.w476069.v011509
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open w399838.w476069 (w165622)
theorem _root_.w399838.w476069.w522630 : w982008 (w534253 · 4) w602351 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, hc⟩ := w165622 σ hR sz
  obtain ⟨N, _, hN⟩ : ∃ N, N = 3 * (n + 1) ^ n ∧ ∀ Λ (A : Type) [CommRing A] (B : Subring A), w112899 H B → ∀ g ∈ w247045 H Λ B,
    w689164 H B (w828684 H B {i | H.wt i ∈ Λ}) N g := ⟨_, rfl, w277978 σ⟩
  refine ⟨c + N + 5 * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → w689164 H O.toSubring (w828684 H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, w560602, v', w531508, rfl⟩ := γ'.w001357 (b Λ) (w546576 σ) (w546576 σ) hg
    have p : ∀ {ν g}, g ∈ w938593 H Λ O.toSubring ν → w689164 H O.toSubring (w828684 H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .w938593 γ'.tow161820 h fun i p a q => ⟨w123341 p, p.1, q⟩
    exact ((p a1).mul v556037 (hN Λ K _ γ' s a2)).mul v556037 (((p a3).mul v556037 (.tor w560602)).mul v556037 (p w531508))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show w689164 H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have w693447 : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.v477196 (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (w740360 γ'.two h s t) r1
    rw [w555103.w857491, w555103.w857491, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      w904076 hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := w082909 (H := H) ν ϖ
  have w476996 : ∀ v ∈ w095070 Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (w844146.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ v836415 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : w007812 H Λ O.toSubring (m * (u' * H.w857491 ν ϖ)) (H.w857491 ν ϖ) :=
    ((w927146 hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, w359530 inf_le_left a2, w396951 a2 w476996 ϖ⟩
  obtain ⟨w303567, w824431, w353047⟩ := ((h1.symm γ).mul (H.w857491 (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := w566256 (H := H) (v836415 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := w616895 γ'.tow161820 nd hs a1
  rw [w770310, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at w353047
  have w042049 := w545267 γ γ'.tow161820 nd hs (fun i q => by rw [p2 i q, mul_zero]) (w353047 ▸ w740360 γ'.two w824431)
  refine ((((w689164.F fun i q => ⟨w123341 ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ w042049 i⟩).mono e fun _ _ => id).mul w693447
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (w844146.1 q.2.1).1, q.2.2, mul_mem (w910959 hϖ (by rw [w476996 _ q.2.1]; omega)) q.2.2⟩)).mul w693447
    (.w938593 γ'.tow161820 a3 fun i p a q => ⟨w123341 p, p.1, q, mul_mem (w910959 hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id
theorem _root_.w399838.w476069.w405855 : w982008 (w534253 · 4) w640954 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, hc⟩ := w165622 σ hR sz
  refine ⟨c + 5, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, w095252 (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.w405855 (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩
end w581521.w476069.v011509
namespace w581521.w476069
open Matrix w581521.L
open w399838.w476069 (w982008 w534253 Sc w560715 w815227 w790953 w737895 w841065 w818715 w277978)
open w692049 (w555103)
open v011509 (v174850 w189449 w112899 w682062)
open w293723 (w564480 w875043)
theorem _root_.w399838.w476069.v576702 : w982008 (w534253 · 5) w293723.w195121 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, c0, h1⟩ := w790953 σ sz hT.1
  obtain ⟨c', _ : c' ≤ w534253 R₀ 4, -, h2⟩ := w399838.w476069.w133764 n l H σ R₀ hR sz
  refine ⟨c + c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ w269440 ok μ ν b m w247127 w187560 => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.v791575
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, w875043 H Λ O.toSubring ϖ ν (H.w857491 ν' ϖ) → w773707 H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, w875043 H Λ O.toSubring ϖ ν g → ∃ η, w773707 H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        w875043 H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, w456038, k', w475049, rfl⟩
      obtain ⟨η, a, d⟩ := σ.v202846 Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.w920689 a
      obtain ⟨s', w624511, w886459, -⟩ := γ'.w086024 s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, v011509.w414510 q z⟩, _, mul_mem w456038 s1, _,
        mul_mem w624511 w475049, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, w886459, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.w857491 ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ w269440 (ok.le le_add_self) _ (w202949 (v011509.w821735 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := w269440
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.w710985 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, w560602⟩ := nb (-ν) _ w187560
  have w450000 : H.w857491 ν ϖ * k * H.w857491 (-ν) ϖ ∈ w990568 H ν Λ O.toSubring ϖ :=
    w166664.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, w573136, mul_one]⟩
  obtain ⟨r, r1, r2, w080042⟩ := γ'.w567566 w450000
  have w531508 : r * b * H.w857491 ν ϖ = H.w857491 (ν + μ') ϖ * y := by
    rw [← w571527, ← one_mul (_ * y), ← w080042, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.w857491 (-ν) ϖ), ← mul_assoc (H.w857491 (-ν) ϖ),
      w573136, one_mul, mul_assoc _ k, ← mul_assoc k, ← w560602, ← mul_assoc (H.w857491 ν ϖ), ← mul_assoc (H.w857491 ν ϖ), v011509.w082909, one_mul]
  obtain ⟨μ'', w747348, t, w583709, z, w462446, w810668⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, w456038, k', w475049, rfl⟩ := w247127
    exact ⟨_, mul_mem r1.1 w456038, k', w475049, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ w990568 H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.w857491 η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.w857491 ν ϖ = H.w857491 (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.w567566 p
    obtain ⟨-, y', w223984, y2⟩ := w166664.1 t1
    refine ⟨_, mul_mem w223984 a3, ?_⟩
    rw [sub_eq_neg_add, ← w571527, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← w531508, e]
    simp only [← mul_assoc t', ← mul_assoc (H.w857491 (-η) ϖ), t2, w573136, one_mul]
  obtain ⟨y', w223984, y2⟩ := q w583709 w810668
  obtain ⟨y'', w501625, w822701, -⟩ := γ'.w086024 w223984
  obtain ⟨s, s1, s2⟩ := γ.w920689 (σ.w492761 (Λ := Λ) (ν := ν + μ') (σ.w793683 (p := (· ≤ 1)) a1.symm m1) (σ.w793683 (p := (· ≤ 1)) w747348.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, w462446, y'', w501625, by rw [y2, mul_assoc, w822701, mul_one]⟩))
  obtain ⟨s', w624511, w886459, -⟩ := γ'.w086024 (w359530 inf_le_left s1)
  have w623347 : r * b = t * s * H.w857491 μ' ϖ * (s' * z) := by rw [w810668, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, w886459, one_mul]
  have w355749 := mul_mem w583709 (w647682 s1)
  exact ⟨μ', _, _, _, γ.w920689 a1, w450000, w355749, w166664.2 ⟨mul_mem w624511 w462446, by simpa only [add_sub_cancel_right] using q w355749 w623347⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← w623347, ← mul_assoc, r2, one_mul]⟩
open Polynomial in
theorem _root_.w399838.w476069.w030235 : w982008 (w534253 · 5) w293723.w810433 rfl := fun n l H σ R₀ hR sz => by
  have hT := w560715 hR sz
  obtain ⟨c, _, c0, h1⟩ := w790953 σ sz hT.1
  obtain ⟨c', _ : c' ≤ w534253 R₀ 4, -, h2⟩ := w399838.w476069.w522630 n l H σ R₀ hR sz
  refine ⟨c + 2 * c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have w790841 : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : w427199 n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ w990568 H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, w647682 (w202949 ?_)⟩
    exact (w935568 fun ν u a b => Submonoid.mem_comap.2 (w956639 C ν u ▸ w553200 ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, w042049, w182631⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, w747348, w583709, w462446, w810668⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, w124579 _ t2, w583709]; simp [mul_assoc], by rw [map_mul, w124579 _ t2, w462446]; simp [v757584],
      mul_mem (w988508 p1 p2 (mul_mem (cm _ w042049) w790841) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ w182631) w790841)) w810668⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : w427199 n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, w689330, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := w747348 a j
    rw [List.length_cons]; omega
end w581521.w476069
