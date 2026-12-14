import P.M12285
import P.M86607
import P.M71022
import P.M98796
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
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
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
end
theorem w948450 (c₁ c₂ c₃ : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 c₁).v873474 ((w399838.Y.w943200 c₂).v873474 (w399838.Y.w943200 c₃))) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => w064141 h (w012584 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (w533347 h (u.trans_eq (pow_one X).symm) (w533347 h (w533347 h (v.trans_eq (pow_one X).symm) w) (w012584 (by positivity)
      (w533347 h (w533347 h (v.trans_eq (pow_one X).symm) (w533347 h (w533347 h (w012584 n.cast_nonneg w) (w012584 n.cast_nonneg w)) (w012584 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem w059557 {S : w911996} (w750059 : w209888.w582333 S) (w657456 : w209888.w772020) (w338389 : w988332) (w070244 : w036056) (fl : w476440) (w500984 : w218091) (cr : w926680.v782114 D)
    (g : w933418.w132440 (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 D).v873474 ((w399838.Y.w943200 s).v873474 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 g).v873474 (w399838.Y.w943200 c₁))))) (w399838.Y.v836415 2) w399838.Y.w943200 fun (c₂ : ℕ) => ∀ ξ y (E : w196953 s D) k η U t Λ
    (q c : w427199 s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.w662836 ξ y E → (S.C D).w231743 k y → (S.C D).v489348 k y η → w242892 s U t y Λ (q * E) → D.v699124 U B → v298013 s.H.L q → w925180 s.H s.μ q →
    w940399 D D n θ → v159054 θ y = y → E * v083616 θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : w295602 s.s.N (MvPowerSeries (Fin (v231836 s Λ)) ℂ), w135607 s.H s.μ ⊤ W ∧ w135607 s.H s.μ ⊤ W' ∧ w135607 s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      w925180 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ w925180 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 (X ^ c₂) ((W i).coeff ν) ∧ w630828 (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, w750059⟩ := w750059 D cr
  obtain ⟨c₂, w657456⟩ := w657456 D cr
  obtain ⟨c₄, c0, nu⟩ := w948450 c₁ c₂ c₃
  choose ce w602661 w070244 using fun d => (w070244 d 3).ex
  choose w391106 w602661 w500984 using fun d => (w500984 D _ s K N g d 3 fd).ex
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
theorem w071739 (ch : w581521.N.w722121) : w576935 := by
  intro S w750059 w657456 ta _ w338389 w648733 gt w070244 fl w500984 li D G _ cr
  have w733344 := G.w672876.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ w602661 co using fun g => (w059557 (s := G.tow681938) w750059 w657456 w338389 w070244 fl w500984 cr g w733344.fin.2.1 c₁).ex
  obtain ⟨c₃, w462446⟩ := w399838.w814828.w150894 (S := (w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 G))) w733344.fin.1 c₂ fun _ m => w399838.w814828.w829312 (g := G) m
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
