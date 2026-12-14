import P.M99086
import P.M37634

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w688618
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.L w581521.w438664.Q Filter Topology
open w933418 (w940399 v159054 v083616)
open Lie (v298013)
variable {D : w063846} {C : D.v410370} {s : w681938} {E : w196953 s D} {q c : w427199 s.s.N ℂ} {x y : w295602 D.n ℝ} {Z a z : w295602 s.s.N ℂ} {Λ : w476069.v574918 s.l}
  {U : w508236 D.n} {t : w295602 D.n ℤ} {N M : ℕ} {θ : w427199 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : w933418.w132440 C s.s K N} {ξ : g.R →+* ℂ}
open W (w134706)
open w442963 (w831427 w639026 w966118 w251762)

theorem w731500 (ch : w581521.N.w722121) (p : v071449 s E 0 y) (e : E *ᵥ v337716 y = v130047 s)
    (h : ∀ Z, w135607 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) : a = 0 := by
  have G := w113447 s
  have h : ∀ Z, w135607 s.H s.μ ⊤ Z → v139598 s.H s.μ ℂ *ᵥ ex s.H Z *ᵥ a = 0 := fun Z l => funext fun i => by
    rw [v139598, mulVec_diagonal]; split_ifs with b <;> simp [h Z l i, *]
  have lo : ∀ v, w135607 s.H s.μ ⊤ (v139598 s.H s.μ ℂ *ᵥ v) := fun v => w664606 (by rw [mulVec_mulVec, v747052]) fun _ _ => trivial
  have pm : ∀ v : w295602 s.s.N ℂ, w734571 s.H {w | w ⬝ᵥ s.μ ≤ -1} v → v139598 s.H s.μ ℂ *ᵥ v = v := fun v b => w303802 (Λ := ⊤) fun i e =>
    ⟨le_antisymm (b i e) (abs_le.1 (G.w i)).1, trivial⟩
  have du : ∀ u, (∀ Z, w135607 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ u = 0) → ad s.H.L ℂ u * v139598 s.H s.μ ℂ = 0 ∧
      v139598 s.H (-s.μ) ℂ * ad s.H.L ℂ u = 0 := fun u b => by
    have c : ad s.H.L ℂ u * v139598 s.H s.μ ℂ = 0 := Matrix.ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, w605519, b _ (lo _), neg_zero, zero_mulVec]
    exact ⟨c, transpose_eq_zero.1 (((isUnit_iff_isUnit_det _).2 G.k).mul_left_eq_zero.1 (by
      rw [transpose_mul, mul_assoc, w058631, ← mul_assoc, w003932, neg_mul, mul_assoc, c, mul_zero, neg_zero]))⟩
  have w080424 : w601201 s.H s.μ ℂ = v139598 s.H (-s.μ) ℂ - v139598 s.H s.μ ℂ := by
    rw [w601201, v139598, v139598, diagonal_sub]
    refine congrArg _ (funext fun i => ?_)
    have := abs_le.1 (G.w i)
    rcases (by omega : s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1) with b | b | b <;> simp [b]
  have h0 := h 0 fun _ b => (b rfl).elim
  rw [w720762, one_mulVec] at h0
  have h1 : ∀ Z, w135607 s.H s.μ ⊤ Z → v139598 s.H s.μ ℂ *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 ∧ ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => by
    have b := h Z l
    have b' := h _ (w000172 l)
    rw [← pm _ ((w161820.lo l).v481252 ((w161820.lo l).v481252 (T := {w | w ⬝ᵥ s.μ ≤ 1}) (U := {w | w ⬝ᵥ s.μ ≤ 0}) (x := a) (fun i _ => (abs_le.1 (G.w i)).2)
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 1) => (add_dotProduct u v s.μ).trans_le (by omega))
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 0) => (add_dotProduct u v s.μ).trans_le (by omega))]
    simp only [ex, w846479, neg_sq, add_mulVec, mulVec_add, one_mulVec, h0, neg_mulVec, mulVec_neg, smul_mulVec, mulVec_smul,
      Ring.inverse_eq_inv'] at b b'
    rw [pow_two, ← mulVec_mulVec] at b b'
    exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • (b - b'), by linear_combination (norm := module) b + b'⟩
  have h2 : ∀ Z', w135607 s.H s.μ ⊤ Z' → ∀ Z, w135607 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z' *ᵥ a = 0 := fun Z' l' Z l => by
    have b := (h1 _ (w782709 l l')).2
    rw [w512220, add_mulVec, add_mulVec, mulVec_add, mulVec_add, (h1 Z l).2, (h1 Z' l').2, L.v511422 Z' Z, G.w085426 l' l, w611040, zero_mulVec] at b
    linear_combination (norm := module) (2 : ℂ)⁻¹ • b
  have h3 : v139598 s.H (-s.μ) ℂ *ᵥ a = 0 := G.w065835 fun v => by
    obtain ⟨b, b'⟩ := du _ (h2 _ (lo v))
    have := w891079 (L := s.H.L) (ad s.H.L ℂ (v139598 s.H s.μ ℂ *ᵥ v) *ᵥ a) G.h
    rw [G.w371642, w080424, mul_sub, b, sub_zero, trace_mul_comm, b', trace_zero, w605519, neg_dotProduct, w519622, neg_neg, w605519, G.w371642, w080424,
      sub_mulVec, h0, sub_zero, mulVec_neg, dotProduct_neg, neg_eq_zero, w198395, mulVec_mulVec, ← w058631, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, v747052] at this
    rwa [w198395]
  have a0 : w734571 s.H {w | w ⬝ᵥ s.μ = 0} a := fun i b => by
    have := congrFun (show w601201 s.H s.μ ℂ *ᵥ a = 0 by rw [w080424, sub_mulVec, h0, h3, sub_zero]) i
    simpa [w601201, mulVec_diagonal, b] using this
  have h4 : ∀ Z, w135607 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => (pm _ ((w161820.lo l).v481252 a0
    fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ = 0) => (add_dotProduct u v s.μ).trans_le (by omega))).symm.trans (h1 Z l).1
  obtain ⟨S, u⟩ := (w106151.1 p).2.1
  refine (u.w410163 a).symm.trans ((u.ker _).2 fun x m => ?_)
  obtain ⟨l, b⟩ := w667821 ch p e m
  generalize E *ᵥ D.co y x = Z at l b
  have b := w664606 (Λ := ⊤) (w718892.1 (w106151.1 (w568379.2 b)).2.2) fun _ _ => trivial
  have b : ad s.H.L ℂ a *ᵥ (v130047 s - (ex s.H (-Z) * E) *ᵥ v337716 x) = 0 := by
    rw [← w303802 (μ := -s.μ) (Λ := ⊤) fun i e => ⟨a0.ad.v481252 (U := {w | w ⬝ᵥ (-s.μ) = -1}) (T := {w | w ⬝ᵥ (-s.μ) = -1}) (fun i e => (b i e).1)
      (fun u (b : _ = _) v (c : _ = _) => show _ = _ by rw [add_dotProduct, c, dotProduct_neg, b]; rfl) i e, trivial⟩, mulVec_mulVec,
      (du a h4).2, zero_mulVec]
  rw [mulVec_sub, v130047, mulVec_smul, w605519, G.w371642, w080424, sub_mulVec, h0, h3, sub_zero, neg_zero, smul_zero, zero_sub, neg_eq_zero,
    ← mulVec_mulVec, ← show ex s.H (-Z) *ᵥ a = a by simp [ex, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h4 _ (w000172 l)],
    ← w954675.w059037 (G.w107602 (w000172 l)).1.2, (mulVec_injective_of_isUnit (G.w107602 (w000172 l)).1.1).eq_iff' (mulVec_zero _)] at b
  rw [w063846.w046811, u.as, w605519, b, neg_zero, mulVec_zero]
theorem w438728 (p : v071449 s E 0 y) : w242892 s ⊤ 0 y ⊤ E := by
  have z : w684624 (0 : w295602 D.n ℤ) = 0 := funext fun _ => Int.cast_zero
  obtain ⟨S, u⟩ := (w106151.1 p).2.1
  refine ⟨⟨⟨p.1, fun _ _ _ _ => trivial, L.w889875⟩, trivial, fun _ _ => by rw [z, w611040, zero_mulVec], fun a _ h b _ => h b trivial, 0,
    trivial, fun _ _ => trivial⟩, p, Set.ext fun v => ⟨fun _ _ _ => trivial, fun _ => ⟨_, ⟨by
      rw [show (fun i => ((0 : w295602 D.n ℤ) i : ℂ)) = 0 from funext fun _ => Int.cast_zero, w611040, zero_mulVec], fun x _ => ?_⟩, u.w410163 v⟩⟩⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ _)]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, L.w889875, funext fun j => by
    simp only [v337716, Pi.single_apply]; split_ifs <;> simp⟩)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
theorem w064141 (u : a ≤ X ^ i) (l : i ≤ j) : a ≤ X ^ j := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem w533347 (u : a ≤ X ^ i) (v : b ≤ X ^ j) : a + b ≤ X ^ (i + j + 1) := by
  have := w064141 h u (Nat.le_add_right i j)
  have := w064141 h v (Nat.le_add_left j i)
  rw [pow_succ]; nlinarith [pow_pos (show 0 < X by linarith) (i + j)]
omit h in
theorem w012584 (a0 : 0 ≤ a) (u : a ≤ X ^ i) : a ^ j ≤ X ^ (i * j) := pow_mul X i j ▸ pow_le_pow_left₀ a0 u j
end
theorem v952775 (c₁ c₂ c₃ : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => w064141 h (w012584 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (w533347 h (u.trans_eq (pow_one X).symm) (w533347 h (w533347 h (v.trans_eq (pow_one X).symm) w) (w012584 (by positivity)
      (w533347 h (w533347 h (v.trans_eq (pow_one X).symm) (w533347 h (w533347 h (w012584 n.cast_nonneg w) (w012584 n.cast_nonneg w)) (w012584 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem v537254 {S : w911996} (w750059 : w209888.w933428 S) (w657456 : w209888.w238320) (w338389 : w988332) (w070244 : w883935) (fl : w476440) (w500984 : w018287) (cr : w926680.v782114 D)
    (g : w933418.w132440 (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : ∃ c₂ : ℕ, ∀ ξ y (E : w196953 s D) k η U t Λ
    (q c : w427199 s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.w662836 ξ y E → (S.C D).w231743 k y → (S.C D).v489348 k y η → w242892 s U t y Λ (q * E) → D.v699124 U B → v298013 s.H.L q → w925180 s.H s.μ q →
    w940399 D D n θ → v159054 θ y = y → E * v083616 θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : w295602 s.s.N (MvPowerSeries (Fin (v231836 s Λ)) ℂ), w135607 s.H s.μ ⊤ W ∧ w135607 s.H s.μ ⊤ W' ∧ w135607 s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      w925180 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ w925180 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 (X ^ c₂) ((W i).coeff ν) ∧ w630828 (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, w750059⟩ := w750059 D cr
  obtain ⟨c₂, w657456⟩ := w657456 D cr
  obtain ⟨c₄, c0, nu⟩ := v952775 c₁ c₂ c₃
  choose ce w070244 using fun d => w070244 d 3
  choose w391106 w500984 using fun d => w500984 D _ s K N g d 3 fd
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * w391106 d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de w087246 w105579 hk f e x1 w838305 w862646 => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on w087246 w105579 hk f e
  obtain ⟨w247127, w187560, -⟩ := w338389 D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := w394260 on
  have w512593 := ho.1
  have w450000 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w468464 : 2 ≤ X := by linarith
  have w778853 : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n w468464 (add_nonneg w450000 w512593) x1 w838305 w862646
  have p := hk.1
  have w750059 := w750059 y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← w187560] at w750059
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 ((X ^ c₄) ^ (ce (v231836 s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (v231836 s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, w047994, w260135, w645496⟩ := w750059 (fun i => .X (J (finSuccEquiv _ i))) hi ho (w115923 A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (w518282 hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := w991203.1 hk; ⟨A, B, a, b⟩⟩ (w657456 y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := w645496 _ (w247127 ⟨_, w952639 l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, w651995 (d := v231836 s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine w831427 (w070244 _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (w468464.trans w778853) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans w047994).trans nu)
      (fun μ => ?_) (fun i => w831427 ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact w581521.W.w249835.mono (w260135 μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (v231836 s Λ) + 1)) ^ w391106 (v231836 s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * w391106 d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * w391106 d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have w500984 := fun ψ W => w500984 (v231836 s Λ) _ ξ ψ W ((w468464.trans w778853).trans (le_self_pow₀ (by linarith) (ce (v231836 s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨w831427 (w500984 _ _ m (fun j => key (.inl j)) i ν d) b,
    w831427 (w500984 _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem w145165 {A : Type} [CommRing A] (G : w161820 s.H s.μ A) {k : w427199 s.s.N A} {Z Z' : w295602 s.s.N A} (a : w231902 s.H ⊤ k) (l : w135607 s.H s.μ ⊤ Z)
    (l' : w135607 s.H s.μ ⊤ Z') (f : w925180 s.H s.μ (ex s.H (-Z) * k)) (f' : w925180 s.H s.μ (ex s.H (-Z') * k)) : Z = Z' := by
  have n : ∀ {Z : w295602 s.s.N A}, w135607 s.H s.μ ⊤ Z → w135607 s.H s.μ ⊤ (-Z) := fun l i e => l i (neg_ne_zero.1 e)
  have b : w135607 s.H s.μ ⊤ (-Z + Z') := w734571.add (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : w476069.v574918 s.l)}) (n l) l'
  have := G.w767007 (w304167 (k := ex s.H (-Z + Z')) f' (w433939 (w939312 (G.w107602 (n l')) a)).isRegular (by
    rwa [← mul_assoc, ← G.w958366 b (n l'), add_neg_cancel_right]))
  rwa [G.w587601 b, mulVec_add, G.w749617, w303802 b, zero_add, neg_add_eq_zero] at this

theorem v818239 (ch : w581521.N.w722121) : w996802 := by
  intro S w750059 w657456 ta _ w338389 w648733 gt w070244 fl w500984 li D G _ cr
  have w733344 := G.w672876.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ co using fun g => v537254 (s := G.tow681938) w750059 w657456 w338389 w070244 fl w500984 cr g w733344.fin.2.1 c₁
  obtain ⟨c₃, w462446⟩ := (w733344.fin.1.image c₂).bddAbove
  obtain ⟨c₄, li⟩ := li G.tow681938 fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := w733344.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := w883369 (w009536 (s := G.tow681938) on)
    have a := (w113447 _).v480196.w107602 l
    exact w731500 ch (w020202 (w009536 on) (w860305 a).1 (v165967 f (w433939 a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (w433939 a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := w009536 (s := G.tow681938) on
  obtain ⟨q, w087246, w105579, Λ, A⟩ := w648733 D _ E y p U t ge
  have w087246 := w550488 w087246
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (v505063 ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := w456816 T p (v505063 ge)
  have w512593 := ho.1
  have w450000 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, w247127, -, w617143, w187560, w020316, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de w087246.1 w105579 T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, w223984, v3, y2, f2, w207706, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (w438728 (w020202 p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have w468464 : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 w468464 ⊢
  have b := w064141 w468464 le_rfl ((w462446 ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have w916073 := w468464.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : w295602 G.s.N (MvPowerSeries (Fin d) ℂ)}, v298013 G.H.L q → w925180 G.H G.μ q → w135607 G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → w925180 G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (w113447 G.tow681938).map (MvPowerSeries.C (σ := Fin d))
    have f := w384863 f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.w477719, G'.w477719, show _ ∘ W = 0 from funext w, w720762, mul_one] at f
    exact congrFun (w145165 (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (w113447 _) (v599770 a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, w720762, one_mul])) i⟩
  have G' := (w113447 G.tow681938).map (MvPowerSeries.C (σ := Fin (v231836 G.tow681938 ⊤)))
  obtain rfl := w145165 G' (w939312 (w179757 (v599770 c1) _) (G'.w107602 v1)) w223984 v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ w207706)
  obtain ⟨L, l1, w079641⟩ := (li _ Λ q W Z w916073 w087246.1 w247127 w617143 (c0 w087246.1 w105579 w617143 w187560 f1) w020316 f1 fun i ν d => w831427 (h1 i ν d).1 b).1
  have w702372 := (li _ ⊤ c V Y w916073 c1 v1 w223984 (c0 c1 c2 w223984 v3 f2) y2 f2 fun i ν d => w831427 (h2 i ν d).1 b).2 rfl
    fun i ν d => w831427 (h2 i ν d).2 b
  rw [← pow_mul] at w702372 l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => w831427 (l1 i j) (w064141 w468464 le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [w731518 gt A w087246.1, hc, w079641]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine w831427 (sub_eq_add_neg (c i j) _ ▸ w639026 (B' := 0) (w702372 i j) (w966118 (w251762 ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ w533347 w468464 le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]

end w581521.w438664.w688618
