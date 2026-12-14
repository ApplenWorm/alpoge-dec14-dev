import P.M26097
import P.M15574
import P.M94854
import P.M67818

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix Finset w581521.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : w148367 n} {h : w295602 n ℚ_[q]} {E : ℤ → w427199 n ℚ_[q]} {τ τ' κ κ' : w427199 n ℚ_[q]}
abbrev w539048 (q : ℕ) [Fact q.Prime] : Subring ℚ_[q] := (NormedField.valuation (K := ℚ_[q])).integer
theorem v556037 : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
variable (H : w351293 L c h E)
include H
theorem w508426 (i : ∀ i, w231743 (w539048 q) (E i)) {s : ℤ} (hs : |s| ≤ c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ (s * i) • E i) :
    w231743 (w539048 q) (((q ^ (c₀ * c) : ℕ) : ℚ_[q]) • τ) := fun a b => by
  rw [← mul_one τ, ← H.sum, mul_sum, smul_sum, Matrix.sum_apply]
  refine sum_mem fun k m => ?_
  obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((c₀ * c : ℕ) : ℤ) + s * k by
    have := mul_le_mul hs (abs_le.2 (mem_Icc.1 m)) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at this
    rw [Nat.cast_mul]
    linarith [neg_abs_le (s * k)])
  rw [t, smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ v556037, e, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ q) l) (i k a b)
theorem w329412 (c0 : 0 < c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ ((c₀ : ℤ) * i) • E i) (u : IsUnit τ) (a : w954675 L κ) (e : κ' * κ = 1)
    (i : w231743 (w539048 q) κ) (i' : w231743 (w539048 q) κ') (z : τ * κ * E 0 = E 0) :
    (∀ m, 0 < m → ∀ a b, (τ * κ) ^ m *ᵥ a = a → (τ * κ) ^ m *ᵥ b = b → ad L _ a *ᵥ b = 0) ∧
      (τ * κ - 1).rank ≤ (minpoly ℚ_[q] (τ * κ)).natDegree - 1 := by
  have z' : κ * E 0 = E 0 := u.mul_left_cancel (by rw [← mul_assoc, z, t, mul_zero, zpow_zero, one_smul])
  obtain ⟨w, w579066, hw⟩ := H.v791575 _ ((a h).trans (by rw [show κ *ᵥ h = h by
    simpa only [← mulVec_mulVec, H.self] using congrArg    (· *ᵥ h) z'])) e i i' z'
  have N : ∀ k : ℤ, ‖w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)‖ = ‖(q : ℚ_[q])‖ ^ ((c₀ : ℤ) * k) := fun k => by
    rw [norm_mul, norm_zpow, show ‖w k‖ = 1 from congrArg NNReal.toReal (hw k).1, one_mul]
  have J := zpow_right_injective₀ (norm_pos_iff.2 (v556037 (q := q))) Padic.norm_p_lt_one.ne
  have c1 : (c₀ : ℤ) ≠ 0 := by omega
  refine H.w471465 (s := fun k => w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)) (fun k => by
    rw [mul_assoc, (hw k).2, mul_smul_comm, t, smul_smul]) (by simp [w579066]) (fun k l e => mul_left_cancel₀ c1
      (J ((N k).symm.trans ((congrArg norm e).trans (N l))))) fun k w450000 m m0 e => mul_ne_zero c1 w450000 (J ?_)
  have := congrArg norm e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne', N] at this
  exact this.trans (zpow_zero _).symm
end
variable {D : w063846} {C : D.v410370} {p N N' : ℕ} {a b g : w427199 D.n (w119390 p)} {𝔱 : w508236 D.n} {π : w427199 D.n ℚ}
abbrev ev (q : w661628 p) : w427199 D.n (w119390 p) →+* w427199 D.n ℚ_[q.1.1] := (Pi.evalRingHom _ q).mapMatrix
theorem w652441 (h : ∀ q, ev q a = ev q b) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem w320008 {q : w661628 p} (h : w153377 q 1 a) : w231743 (w539048 q.1.1) (ev q a) := h
theorem w017802 (h : w541669 N a) (h' : w541669 N' b) : w541669 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  w061686.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (w061686.1 h.2.2.1 q).w078504 (w061686.1 h'.2.2.1 q), w061686.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (w061686.1 h'.2.2.2 q).w078504 (w061686.1 h.2.2.2 q)⟩
theorem w036898 (h : w541669 N a) : w541669 N a⁻¹ := ⟨h.1, isUnit_nonsing_inv_iff.2 h.2.1, h.2.2.2, by
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.1)]; exact h.2.2.1⟩
theorem w852816 {θ : w427199 D.n ℚ} (h : w933418.w940399 D D N θ) : w541669 N (w342685 p θ) := by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, B, e'⟩ := K.w991203.1 h
  exact ⟨h0, .of_mul_eq_one _ (K.w735497 h), w061686.2 fun q => by rw [← w556455, ← e]; exact w688415 A,
    w061686.2 fun q => by rw [K.w803080 h, ← w556455, ← e']; exact w688415 B⟩
theorem w088409 (j : w071842 𝔱 π) (e : a * a⁻¹ = 1) : w878625 a 𝔱 g ↔ g * (a⁻¹ * w342685 p π * a) = a⁻¹ * w342685 p π * a := by
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · have : a * g * (a⁻¹ * w342685 p π) = w342685 p π := Matrix.ext fun i k => by
      have := congrFun (h _ (j.1 (Pi.single k 1))) i
      rwa [mulVec_single_one, mulVec_mulVec, ← mul_assoc] at *
    conv_rhs => rw [← this, ← mul_assoc, ← mul_assoc a⁻¹, mul_eq_one_comm.1 e, one_mul, mul_assoc]
  · have := congrArg (a * · * a⁻¹) h
    simp only [← mul_assoc, e, one_mul] at this
    rw [mul_assoc _ a, mul_assoc _ a, e, mul_one, mul_one] at this
    rw [← j.2.1 x m, ← w847931, mulVec_mulVec, mulVec_mulVec, this]
theorem w006725 (s c₁ c₂ : ℕ) : ∃ K : ℕ, ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.w951349 s).w173738 (Le.c a.1 1)).v558972 ((((((Le.c a.1 3).v558972 N).v558972 p).w951349 c₁).w173738
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
theorem w760441 (h3 : 3 < p) (h : a ∈ w784683 D p 3) : w541669 1 a := ⟨one_pos, .of_mul_eq_one _ (K.w282462 h3 h.1),
  w061686.2 fun q => by rw [Nat.cast_one, one_smul]; exact K.w367226 h, by rw [Nat.cast_one, one_smul]; exact h.2.2⟩
theorem v918804 (h3 : 3 < p) {G : Set (w427199 D.n (w119390 p))} (G2 : G ⊆ w234091 D p) (w109143 : ∀ g ∈ w234091 D p, Lie.v298013 D.L g) {c c₀ : ℕ} (c0 : 0 < c₀)
    (q : w661628 p) (w557516 : ∀ h, w306800.w873665 D q.1.1 h → ∃ τ ∈ G, (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : w295602 D.n ℚ_[q.1.1]) (i : ℤ),
      ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • x)
    (k : a ∈ w784683 D p 3) (j : w071842 𝔱 π) (s : w565168 D c π q.1.1) : ∃ τ ∈ G, (∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1) ∧ w878625 a 𝔱 τ ∧
      w541669 (q.1.1 ^ (c₀ * c)) τ ∧ ∀ η, ∀ κ ∈ w784683 D p 3, ev q η = ev q τ * ev q κ → w878625 a 𝔱 η → w280789 D q η ∧
        ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1 := by
  classical
  obtain ⟨_, h, E, H, e0, w680519⟩ := s
  have r := K.w282462 h3 k.1
  have hm := fun g (m : g ∈ w234091 D p) => B.w883293 (Pi.evalRingHom _ q) (w109143 g m).2
  have l : ∀ g ∈ w234091 D p, ∀ q, ev q g⁻¹ * ev q g = 1 := fun g m q => by rw [← map_mul, K.w994853 h3 m, map_one]
  have H' := H.conj (g := ev q a⁻¹) (hm _ (K.w520097 h3 k).1) (mul_eq_one_comm.1 (l a k.1 q))
  have w774279 : ∀ i, w231743 (w539048 q.1.1) (ev q a⁻¹ * E i * ev q a) := fun i => ((w320008 (w367226 k q).2).mul (w680519 i)).mul (w320008 (w367226 k q).1)
  have e1 : ev q a⁻¹ * E 0 * ev q a = ev q (a⁻¹ * w342685 p π * a) := by rw [map_mul, map_mul, e0]; rfl
  obtain ⟨τ, m, t1, t2⟩ := w557516 _ ⟨_, H'.w084346⟩
  have t : ∀ i, ev q τ * (ev q a⁻¹ * E i * ev q a) = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • _ := fun i =>
    mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, smul_mulVec]; exact t2 _ i (by rw [mulVec_mulVec, H'.le, smul_mulVec]))
  have w823203 : ∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1 := fun q' z => ⟨t1 q' z, by
    rw [← l τ (G2 m) q', show ev q' τ = 1 from t1 q' z, mul_one]⟩
  have d : ∀ (g : w427199 D.n (w119390 p)) (N : ℕ), (∀ q', q' ≠ q → ev q' g = 1) → w231743 (w539048 q.1.1) ((N : ℚ_[q.1.1]) • ev q g) →
      w929197 1 ((N : w119390 p) • g) 0 := fun g N o i => w061686.2 fun q' a b => by
    rcases eq_or_ne q' q with rfl | z
    · exact i a b
    · exact (norm_mul_le (N : ℚ_[q'.1.1]) (g a b q')).trans (mul_le_one₀ (w968726 q' N) (norm_nonneg _)
        ((congrArg norm (congrFun₂ ((o q' z).trans (map_one (ev q')).symm) a b)).trans_le (w701782 a b)))
  refine ⟨τ, m, w823203, (w088409 j r).2 (w652441 fun q' => ?_), ⟨pow_pos q.1.2.pos _, (w109143 τ (G2 m)).1,
    d _ _ t1 (w508426 H' w774279 (Nat.abs_cast c₀).le t), d _ _ (fun q' z => (w823203 q' z).2) (w508426 H' w774279 (s := -c₀)
      ((abs_neg _).trans (Nat.abs_cast c₀)).le fun i => ?_)⟩, fun η κ k' e ta => ?_⟩
  · rw [map_mul]
    rcases eq_or_ne q' q with rfl | z
    · rw [← e1, t, mul_zero, zpow_zero, one_smul]
    · rw [(w823203 q' z).1, one_mul]
  · rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ v556037), ← mul_smul_comm, ← t, ← mul_assoc, l τ (G2 m), one_mul]
  have := w329412 H' c0 t ((w109143 τ (G2 m)).1.map (ev q)) (κ := ev q κ) (hm κ k'.1) (l κ k'.1 q) (w320008 (w367226 k' q).1)
    (w320008 (w367226 k' q).2) (by
    rw [← e, e1, ← map_mul, (w088409 j r).1 ta])
  rw [← e] at this
  refine ⟨fun m m0 a b u v => this.1 m m0 a b (map_pow (ev q) η m ▸ u) (map_pow (ev q) η m ▸ v), ?_⟩
  rw [show (η - 1).map (· q) = ev q η - 1 from (map_sub (ev q) η 1).trans (by rw [map_one])]
  exact this.2
omit [Fact p.Prime] in
theorem small (grp : w993993) (w857745 : w260610) (w546767 : w102268) (rat : w275580) (wr : w074782) (w109143 : w851932.w851079) (f1 : w230523.w459039) (w444202 : w810138.w527224.w248785)
    (w566004 : w810138.w527224.w164138) (ch : w280036 → E.w722121) : w403261 := fun w733844 D C g w996693 => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g w996693
  obtain ⟨c1, -, w857745⟩ := w857745 D C g w996693
  obtain ⟨c2, -, w546767⟩ := w546767 D C g w996693
  obtain ⟨w915672, -, rat⟩ := rat D C g w996693
  obtain ⟨c, c', w150603⟩ := w150603 wr w109143 f1 w444202 w566004 (ch w733844) D
  obtain ⟨K₀, hK⟩ := w006725 (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + w915672 + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy w235882
    ⟨w488808, ⟨x, mt⟩, tg⟩ i f w314287 w583643 w807418 => ?_⟩
  obtain ⟨w979360, G2, w792351, -, w557516⟩ := grp p e he (by omega)
  obtain ⟨w001209, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace w857745 := (w857745 p e he (by omega)).2
  replace w546767 := w546767 p e he (by omega) 3 N γ (w342685 p θ)
  subst he
  have h3 : 3 < p := by omega
  have w086941 := w283741 w792351
  have I := (w979360 e.w611110 (.inl (.inr rfl))).2
  obtain ⟨π, pj, w150603⟩ := w150603 𝔱 x δ N₀ j mt i f w314287 w583643 w807418
  have a0 := log_natCast_nonneg N₀
  have w617143 : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have w020316 : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have w209388 : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have w574720 := K₀.cast_nonneg (α := ℝ)
  generalize w512847 : N * p + log N₀ = Z
  have w749787 : 2 ≤ Z := by linarith
  have w590009 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := v896483 (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 w590009 w150603 (hK Z _ _ N p ⟨w749787, a0, by linarith⟩
    ⟨w749787, log_nonneg w590009, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨w749787, by linarith, by linarith⟩ ⟨w749787, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, w786328, hQ⟩ : ∃ Q : _ × _ → w661628 p, Function.Injective Q ∧ ∀ t, w565168 D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta w807418 lc using fun t => v918804 h3 G2 (fun g u => (w857745 g u).1) c0 (Q t) (w557516 _) w488808 pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, w798844, -⟩ := id bs
  have w592729 : v035323 P (P.v475459 (w342685 p θ)) := w583579 w957932.v419109 (w957932.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.w932978) (w669257.v419109 ok.1)
  have w391106 : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.w994853 h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ w655860 w305028 w449444 w550086 w173977 using fun k => w546767 _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.w915672 h3⟩
    (by simp) (K.w803180 hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨w001209, w592729, G2 (m _), by rw [w391106 _ _ u.1]; exact w760441 h3 w798844, by rw [w391106 _ _ u.2]; exact w852816 hθ⟩
  choose w403562 st using fun k => r2 _ (w305028 k) (w178935 h3 (w173977 k))
  have w := fun k => (r1 _ _ (st k)).2 (w449444 k)
  have w724743 : ∀ g ∈ w476069.G e.H ⊤ e.W.toSubring, e.I g := fun g h => w476069.w740360 (e.v224196 (by omega)) h
  obtain ⟨F, hF⟩ := e.v500975 e.s.N
  obtain ⟨k₁, k₂, w183657, w568829⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (w403562 k)) (by simp)
  have w958949 := fun k => w017802 (w017802 (w807418 (k, i₁ k)) (w760441 h3 (w655860 k))) (w036898 (w807418 (k, i₂ k)))
  have w972854 : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (w786328.ne (a₁ := (k₂, i₂ k₂)) fun u => w183657 (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.w282462 h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (w786328.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.w951349 ⟨w749787, Nat.cast_nonneg _, (hQ t).2⟩ _
  have w396367 := w017802 (w036898 (w958949 k₂)) (w958949 k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → w427199 D.n (w119390 p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at w305028 w449444 w550086 w173977 st w972854 w396367
  have w281353 := K.w994853 h3 (G2 (w305028 k₂))
  have ir := K.w282462 h3 (G2 (w305028 k₂))
  have g1 := (I _ (w305028 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (w305028 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← w281353, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have w588463 := w208219 h3 w086941 (w173977 k₂) (G2 g2)
  rw [w734951, ← mul_assoc, ir, one_mul] at w588463
  obtain ⟨j', s'⟩ := r2 _ g2 (w436521 h3 (w178935 h3 (w173977 k₁)) w588463)
  have e1 : w403562 k₂ * j' = w403562 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := w790433 e.hH.1 (w k₂).1
  have w942729 := Loc.S.mul (w724743 _ gi.1) (hF _ _ (w724743 _ (w k₁).1) (w724743 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 w568829)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at w942729
  have t' := (tg _ g2).1.1 ⟨cm _ w449444, cm _ w550086⟩
  refine ⟨_, j', _, _, ⟨s', cm _ w449444, fun i => ?_⟩, t', w396367, ?_, lc _ _ _ (K.w459576 (K.w520097 h3 (w655860 k₂)) (w655860 k₁)) w972854 t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (w942729.i.pow _) w942729 i
  · rw [mul_one, mul_one]
    exact (((L _).v558972 (L _)).v558972 ((L _).v558972 (L _))).up (by omega)

end w581521.w380013.A
