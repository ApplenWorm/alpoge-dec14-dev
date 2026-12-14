import P.M27194
import P.M89270
import P.M72816
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
local instance (priority := 500) w399838.w930260.w774442 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.e2 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.e2 (n w187536)) w324884 := w689790
local instance (priority := 500) w399838.w930260.w010104 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.w221971 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.w221971 (n w187536)) w324884 := w689790
local instance w399838.w930260.w857348 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.e2 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.e2 n)) w324884 := w689790
local instance w399838.w930260.w357136 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.w221971 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.w221971 n)) w324884 := w689790
set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Matrix NumberField w581521.L w581521.w926680 w581521.w926680.A w581521.w926680.U w581521.w569026 w581521.w569026.w708367 w581521.w569026.w449706 Submodule
open w240050.w620167 (w347119)
open E.w344946 (w112261 w327887)
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w997872)
open NormedSpace (exp)
open scoped N.w931005
variable {D' D E : w063846} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* w427199 D'.n ℚ} {ρ : K →+* w427199 D.n ℚ}
  {ω : K →+* w427199 E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : w427199 D'.n ℚ} {g : w427199 E.n ℚ}
theorem w224714 (w : w349292) (z : w017897) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 12) w399838.w930260.w943200 fun c => ∀ (D' E : w063846) ι X W y, v364617 n W D' → v364617 n W E → w748115 D' E ι 1 X → w581521.W.w467740 D' W y →
    w581521.W.w467740 E (W ^ c) (w039537 ι y) := by
  obtain ⟨c, p⟩ := w896005 w z n
  obtain ⟨d, q⟩ := w845391 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, w624511⟩ := p D' W y (w277309 1) o' s (w287438 (M := 3) (one_mem _)).1 (w278755 (w328507 _) (one_le_two.trans o.2.2.2))
    (by simp [w039537, w277309])
  obtain ⟨A, rfl⟩ := w309456 b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((w343542 (w622489 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (w343542 (w622489 A)).mulVecLin).ge (mem_map_of_mem w624511))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (w454314 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← w564210] at t ⊢
    refine (le_mul_of_one_le_left (w842308 m _) (Nat.one_le_cast.2 (w951349 o'.2.1))).trans ((w715038 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (w052607 o.v224196 (w548571 o.1 o.v224196) t (w842308 s.1.1 _)).trans (w487574 o.v224196 (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (w904604 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (s : v699051 D') (r' : Set.range ρ' = w137743 D')
include s r'
variable (q : Set.range ω = w137743 E) (b : w748115 D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
omit s r' q b h
theorem w701358 (w : w349292) (z : w017897) (w080424 : w818260) : w926680.w432946 := fun n => by
  classical
  obtain ⟨c, sp⟩ := w224714 w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, w748115 D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (w951349 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, w456038, w475049, w303567, w824431⟩ := w397363 s
  obtain ⟨K', _, _, -, ρ', r', w353047, -⟩ := w397363 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, w951349 s'⟩⟩
  have w136914 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 w694113 w033666 w574061 w727708 using fun j : K' →+* K => E.w344946.v044035 s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, w136914, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, w136914 _, and_self]
  replace w574061 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, w136914 _] using w574061 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := w844287 K' K
  have w733626 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have w780697 : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (w825663 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (w353047.trans (l'.trans l)))), Int.natAbs_pos.2 w303567,
    (w733626 b₀.2.2.2.2.1).trans ((u1 _ _).trans (w780697 X)), Nat.div_pos l' (w951349 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := w590595 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := v066965 s' r' (w033666 j) (e2 j) (w574061 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, w502884 (fun x => (w727708 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := w269440 d x
    obtain ⟨A, f⟩ := w824431 _ ((w825663 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (w026011 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have w223984 : ∀ B, |(w825663 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((w694113 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (w475049.trans ((Nat.pow_le_pow_left (w733626 b₀.2.2.2.2.1) _).trans (up (w456038.trans l)))) (w733626 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (w223984 0).trans (Nat.cast_le.2 (w780697 X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (w080424 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (w441847 s' r' (w033666 j) (e2 j) (w574061 j) (w727708 j) a.pos.2.1 a.pos.2.2.1) (a.w357546 i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, w731638⟩, w969539⟩, w120277⟩ := v117186 s' r' (w033666 j) (e2 j) (w574061 j) (w727708 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, w278755 w731638 (le_trans (by omega) (w780697 _))⟩, w969539⟩, ?_, w871686 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, w223984 B, by omega⟩ (e2 j) (w871686 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change w343542 l₁ *ᵥ w343542 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← w932100, w120277, w932100, ← mulVec_mulVec]
  exact congrArg _ e
end w581521.w367924
