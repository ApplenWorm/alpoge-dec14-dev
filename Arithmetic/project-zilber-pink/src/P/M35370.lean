import P.M47977
import P.M91484
import P.M97843
import P.M02019
import P.M04683

set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset w581521.L
open W (w039537 w093127 w137743 v699051 w997872 Pair w921278 w748115 w213904)
open w926680 (w277309 w300119 w704127 w651324 w871141 w373212 w697109 w055914 v468098 w925012)
open w926680.A w569026 w569026.w708367
open w569026.v747052 hiding M
open w399838 (w599178 w123946 w384056)

def w253340 : Prop := ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n R, w399838.w524132 R → n ≤ R → m₀ ≤ R → w063846.n D₀ ≤ R →
  (∀ k, w599178 R (ρ₀ k)) → w599178 R a₀ → w599178 R φ₀ → w599178 R φ₁ → w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ →
  w651324 D₀ (t₀ i) H₀ φ₀ c₀ → v468098 H₀ y' s₀ → w651324 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ w697109 ρ₀ a₀ φ₀, b * w871141 e₁ = w871141 e₁ * b) →
  w399838.w424436.w938946 R ρ₀ w652736 a₀ (w039537 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∃ c ≤ w399838.A 23 R, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    w748115 D₀ D ι X X → w213904 D ι t₀ t → w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e X q → w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e X → w300119 D X α →
    l * α = α * t i → w062698 ρ ψ a (w093127 α) (e i) e' → w921278 X e' → w651324 D l H φ (w039537 (α * ι) c₀) → w921278 1 φ → φ * ι' = α * ι * φ₀ →
    w748115 H₀ H ι' X X → w213904 H ι' s₀ s → w925012 H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : w427199 m ℤ) A, 0 < N →
      A = (fun x => w039537 φ x + w039537 (α * ι) c₀) '' W.w409063 H (w093127 l') → ∀ x ∈ A, ∀ x' ∈ A, w217210 (d * N) g 1 → (w692049.w277309 g)ᵀ * ψ * w692049.w277309 g = ψ →
      w692049.w277309 g * (1 - e') = 1 - e' → w093127 (w692049.w277309 g) * (w269734 ρ z x * w093127 e') = w269734 ρ z x' * w093127 e' * w093127 (w692049.w277309 g) →
      ∃ γ ∈ D.w499190 N, w277309 γ * l = l * w277309 γ ∧ v089970 γ '' A = A ∧ v089970 γ x = x' ∧
        ∀ y, w039537 l y = y → w093127 (w692049.w277309 g) * (w269734 ρ z y * w093127 e') = w269734 ρ z (v089970 γ y) * w093127 e' * w093127 (w692049.w277309 g)

theorem w911302 {R : ℕ} {q : ℚ} (h : w123946 R q) : w384056 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, w399838.K.w891315.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := w399838.K.w891315.v308409 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ w399838.K.w891315.den p1 c' e']
theorem w849025 (k R : ℕ) : w299695.E k R ≤ w399838.A k R := by
  have t : ∀ x j, w299695.w731930 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [w299695.w835149, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [w299695.w781078, w399838.w693945.w160126]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (w299695.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
theorem w580467 {Q c n m : ℕ} (g : w399838.w524132 Q) (h : c ≤ w299695.E 22 Q) (u : n ≤ Q) (v : m ≤ Q) :
    (c.factorial + Q.factorial + 2 * (m * n) + 2 + 2) * (n + 9) * 2 * c * 13 ≤ w399838.A 23 Q :=
  (w299695.v791119 g (w299695.Le.mono (j := 10) (.mul (.mul (.mul (.mul (.add (.add (.add (.add (.v576702 (.v570375 h)) (.v576702 (.v570375 (w299695.w633640 22 Q))))
    (.mul .v952775 (.mul (.v570375 (w299695.w718892 22 v)) (.v570375 (w299695.w718892 22 u))))) .v952775) .v952775) (.add (.v570375 (w299695.w718892 22 u)) .v952775)) .v952775) (.v570375 h))
    .v952775))).trans (w849025 23 Q)
section
variable {D H H' : w063846} {m Q : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a f : w427199 m ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {Ψ w306442 : w427199 m (MvPolynomial (Fin m × Fin m) ℚ)}
variable (ρ ψ a f φ φ') in
abbrev w781969 := w710034 ψ a f (Algebra.adjoin ℚ (w413139 ρ a φ)) (Subalgebra.centralizer ℚ (w413139 ρ a (φ * φ'))) ![LinearMap.range (w600159 ρ),
  LinearMap.range (w600159 ρ ∘ₗ (φ * φ').mulVecLin)]
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
theorem w191311 {y : w295602 D.n ℝ} (F : w781969 ρ ψ a f φ φ' w306442) (hΨ : w236842 (fun U : w055914 ρ ψ a y (φ * φ') f => U.ext) Ψ) : w781969 ρ ψ a f φ φ' Ψ := by
  refine ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, fun g g1 g2 w731638 w969539 w120277 => ?_⟩
  have sk := F.fx.sk
  have w464974 := F.w221971.2.2
  have cm : ∀ {H : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (w413139 ρ a φ) ↔ w871141 b ∈ w697109 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map w853170⟩).trans w233240.symm
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := hΨ g _ rfl (sk.w317477.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (w871141 f, w871141 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (w871141 f, w871141 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (w731638 _ (mul_mem (mul_mem w464974 r) w464974) (by simp only [← mul_assoc, F.w221971.1, mul_assoc _ f f])).eq)
    (w171608 (w233240.1 r))) w969539 w120277
  refine ⟨h1, h2, sk.w317477.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (w871141 1 *ᵥ fun i => x i)
    rw [w455613, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, w481604 i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := w911673 fun i => x i
  rw [w455613] at r
  exact ⟨_, w415854 (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem w152700 (lin : w361084) (g : w399838.w524132 Q) (mQ : m ≤ Q) (w926911 : D.n ≤ Q) (hQ : H.n ≤ Q) (hQ' : H'.n ≤ Q) (w439196 : ∀ k, w599178 Q (ρ k)) (w537118 : w599178 Q a)
    (w848444 : w599178 Q φ) (w044367 : w599178 Q φ') (w302158 : w599178 Q f) (w631462 : ∀ i j, w399838.v071449 Q (Ψ i j)) (F : w781969 ρ ψ a f φ φ' Ψ)
    (hS : B a = Algebra.adjoin ℚ (insert a (Set.range ρ))) : ∃ c ≤ w299695.E 22 Q, w236842 (fun _ : True => w503548 F hS) c := by
  replace g : w299695.w524132 Q := g
  have z : ∀ {α β : Type} {x : Matrix α β ℚ}, w599178 Q x → w391041 0 Q x := fun h i j => w911302 (h i j)
  have s : ∀ {H : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, w391041 1 Q φ → ∀ i, w391041 4 Q (w600159 ρ (φ *ᵥ Pi.single i 1)) := fun h i => by
    rw [mulVec_single_one]
    exact (v648556 g w926911 fun k => w411932 g (w399838.B.w023567.smul (h.v080706 k i) ((z (w439196 k)).mono (l := 1)).v080706)).mono
  have w066881 : w299695.Le 1 Q (m * m) := .mul (.v570375 mQ) (.v570375 mQ)
  have w809400 : m * m ≤ w299695.E 4 Q := w299695.up (w299695.w938564 g w066881.mono)
  have w560602 : w391041 4 Q a := (z w537118).mono
  have e : w413139 ρ a (φ * φ') = Set.range fun o : Option (Fin H'.n) => o.elim a fun i => w600159 ρ ((φ * φ') *ᵥ Pi.single i 1) := by
    rw [Option.range_eq]; rfl
  rw [← w299695.w579519 18 4]
  refine w334655 (g.E 4) w809400 lin F hS (Set.forall_mem_insert.2 ⟨w560602, Set.forall_mem_range.2 fun k => (z (w439196 k)).mono (l := 4)⟩)
    (Set.forall_mem_insert.2 ⟨w560602, Set.forall_mem_range.2 (s (z w848444).mono)⟩) ?_ ((z w302158).mono (l := 4)) fun i j k =>
      w299695.w718892 4 (w911302 ((w631462 i j).2 k)).2
  rw [e]
  exact fun x => w070517 (g.E 4) w809400 lin (w299695.up (w299695.w938564 g (w299695.Le.mono (j := 2) (.mul (by
    rw [Fintype.card_option, Fintype.card_fin]; exact .add (.v570375 hQ') .v952775) w066881))))
    (by exact Option.forall.2 ⟨w560602, s (v387158 g ((Fintype.card_fin _).trans_le hQ) (z w848444) (z w044367))⟩)
end

set_option maxHeartbeats 1000000 in
theorem w955484 (lin : w361084) (pos : w184742) (ld : w570388) : w253340 := by
  rintro D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n Q g₀ w824767 mQ w926911 w439196 w537118 w848444 w044367 d₀ σ₀ cut σ₁ w221971 hc ⟨U, w302158, Ψ, w631462, hΨ⟩
  have p₀ := d₀.pair.1
  have U₀ := (w779527 σ₀).comp (w779527 σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.w373349.superset ⟨cut.w996675.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨_, f⟩, hS, iso, fa⟩ := w971534 d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (w779527 σ₀) (σ₀.w373349.subset ⟨y', cut.w996675.2.2.2, rfl⟩).1 hc U
  replace f := w191311 (y := y₀) f hΨ
  have h0 : H₀.n ≤ Q := σ₀.hom.2.1.ge.trans ((rank_le_height φ₀).trans w926911)
  obtain ⟨c, w879939, c0, core⟩ := w152700 lin g₀ mQ w926911 h0 (σ₁.hom.2.1.ge.trans ((rank_le_height φ₁).trans h0)) w439196 w537118 w848444 w044367 w302158 w631462 f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.w996675.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨w015032, w452364, hda, w941987⟩ : ∃ w015032 : ℕ, 0 < w015032 ∧ (∀ i : Fin m₀ × Fin m₀, ∃ z : ℤ, w015032 • a₀ i.1 i.2 = z) ∧ w015032 = Q.factorial :=
    ⟨_, Q.factorial_pos, fun i => w306437 (w911302 (w537118 _ _)).2, rfl⟩
  have w450218 := f.le.2.1
  have w164545 : e₀ i ∈ Subalgebra.centralizer ℚ (w413139 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, w667805 σ₀])⟩
  refine ⟨(c.factorial + w015032 + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, w941987 ▸ w580467 g₀ w879939 w824767 mQ, ?_⟩
  clear g₀ w879939 w941987
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn w910061 ex R ⟨w568087, hκ, hm⟩ ⟨w430405, w903241, -⟩ hl ⟨A, w053395, eA⟩ de σ w128438 hφ w756057 ex' ⟨β, w205191, hβ⟩
  have p := R.pair.1
  have sk := w436895 p
  obtain ⟨H', φ', ι'', σ', -, hφ', w801742, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) w756057
    (fun _ => ex' j) w205191 hβ
  have U' := (w779527 σ).comp (w779527 σ')
  obtain ⟨h, w552813, A', w230821, hh, w929975⟩ := v379560 p (w779527 σ) _ w205191.2.1
  have w794754 := v438869 w230821 w053395
  have w038366 : A * up ℝ (e i) * v201174 ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (w965663 p w053395).2.1, mul_one]; rfl)
  have cr := w038366 ▸ w057009 p w430405 hl w053395
  have w218171 : A' * A * up ℝ (e i) * v201174 ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (v201174 ψ A), w038366, ← mul_assoc,
      ← (w929975 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← w932100, w667805 σ])).eq, mul_assoc, (w965663 p w230821).2.1, mul_one]
  generalize A' * A = P at w794754 w218171
  obtain ⟨w047994, w260135, w645496⟩ := w965663 p w794754
  obtain ⟨κ, w484959, w392221⟩ : ∃ κ : w427199 m₀ ℚ →ₗ[ℚ] w427199 m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = w568087 ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨w568087.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg w568087 (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have w456038 : κ 1 = 1 := (w392221 (one_mem _)).trans (map_one w568087)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [w392221 r, w392221 s, w392221 (mul_mem r s), ← map_mul]; rfl
  have w076561 : ∀ {x}, x ∈ B a₀ → κ (v201174 w652736 x) = v201174 ψ (κ x) := fun r => by
    rw [w392221 r, w392221 (f.fx.sk.w067924 f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have w750412 : ∀ v, κ (w600159 ρ₀ v) = w600159 ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ w600159 ρ₀) (g := w600159 ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (w392221 (w875734 p₀ _)).trans ((hκ _).2.2.1 k (w481604 k)))
  have w158012 : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : w427199 m₀ ℚ → w427199 m ℝ, ∀ x, P * up ℝ (κ x) * v201174 ψ P = θ x := ⟨_, fun _ => rfl⟩
  have w678877 : ∀ v, θ (w600159 ρ₀ v) = w258383 ρ (h *ᵥ w343542 (α * ι) *ᵥ w729349 v) := fun v => by
    rw [← hθ, w750412, w926562, w645496, w932100, ← w506176, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have w423733 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, w047994, one_mul]
  have w178794 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (w423733 r s).symm.trans ((congrArg θ k).trans (w423733 s r))
  have da' : v201174 ψ (up ℝ a) = -up ℝ a := by rw [w187716, w787245 p, map_neg]
  have w656684 : Commute (up ℝ a) P := w794754.2.1.symm
  have w774017 : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (w656684.mul_right ((w484959 x).map (up ℝ))).mul_right (sk.w067924 da' w656684)
  have w647317 : ∀ {x}, x ∈ B a₀ → v201174 w652736 x = x → v201174 ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.w396367, w187716, ← w076561 r, s, ← mul_assoc]
  have w422123 : θ (e₀ i) = up ℝ e' := by rw [← hθ, w392221 (w450218 w164545), (hκ _).2.2.2.1 i rfl, w218171]
  have w512593 : ∀ v, h *ᵥ w343542 (α * ι) *ᵥ w343542 φ₀ *ᵥ v = w343542 φ *ᵥ w343542 (β * ι') *ᵥ v := fun v => by
    rw [v481252 (show _ = w343542 φ * w343542 ι' by rw [← w932100, ← hφ, w932100]), v481252 hh, w932100, ← mulVec_mulVec]; rfl
  have w305028 : ∀ v, h *ᵥ w343542 (α * ι) *ᵥ w343542 (φ₀ * φ₁) *ᵥ v = w343542 (φ * φ') *ᵥ w343542 ι'' *ᵥ v := fun v => by
    rw [w932100 φ₀, ← mulVec_mulVec, w512593, v481252 (show w343542 (β * ι') * _ = w343542 φ' * w343542 ι'' by rw [← w932100, ← hφ', w932100]), w932100, ← mulVec_mulVec]
  have w234225 : ∀ {G G'} {W : Submodule ℝ (w427199 m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have w992351 : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (w459012 x).toSubmodule, up ℝ a * up ℝ a * y ∈ (w459012 x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have w704880 : ∀ W : Submodule ℝ (w427199 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (w600159 ρ₀ x) ∈ W) → ∀ v, w258383 ρ v ∈ W := fun W k r v => by
    have := w171169 p (w132305 R.cut.1) w910061 (w234225 (G' := v201174 ψ P) w656684 k) (fun x => by
      simpa only [w261683, one_mulVec, ← hθ, w750412, w926562, w506176] using! r x) ((h * w093127 α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, w645496, w261683, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (w239370 (w745806 w552813 w903241)).1.1, one_mulVec] at this
  have w466768 : ∀ W : Submodule ℝ (w427199 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (w600159 ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, w258383 ρ (w343542 (φ * φ') *ᵥ v) ∈ W := fun W k r => w171169 p U' w801742 k fun x => by simpa only [w678877, ← w506176, w305028] using r x
  obtain ⟨r1, w747348, w617143⟩ := w833574 R.den.2.1
  obtain ⟨r2, w583709, w020316⟩ := w833574 R.den.2.2.1
  obtain ⟨w080042, w462446, w209388⟩ := w833574 de
  choose w773159 w810668 w574720 using fun k => w833574 (R.den.1 k)
  obtain ⟨w126696, w623347, w251368⟩ := w833574 ((hκ ⟨_, hS.le (nsmul_mem w158012 w015032)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨w884570, w355749, w640571⟩ := w833574 w910061.1
  obtain ⟨w597132, w331617, w763863⟩ := w833574 (v481606 w128438 (v481606 w205191.2.2 w756057.1))
  have w544947 : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.w996675.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have w709898 : 0 < (w825663 D.L ℤ).det.natAbs ∧ (w825663 D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem (by
    rw [w433707, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, w087246, w269440⟩ := w146505 hn w544947 c.factorial_pos w452364 w747348 w583709 w462446 w810668 w623347 w355749 w331617 w709898
  have w097175 : ∀ {x : w427199 m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} w450000 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one w450000] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => w954871 (w574720 k q (w269440 (.inl k)))
  have w398810 : ∀ x ∈ Λ m, q ^ 2 • v201174 ψ x ∈ Λ m := fun x w => by
    simpa only [w620601, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (w954871 (w020316 q (w269440 (.inr 1)))) (lam w).2.2.1) (w954871 (w617143 q (w269440 (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := w097175 two_ne_zero (by
    obtain ⟨w, r⟩ : w015032 * w126696 ∣ q := w269440 (.inr 3)
    have := w954871 (w251368 _ (dvd_mul_right w126696 w))
    rwa [← w392221 (nsmul_mem w158012 w015032), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (w269440 (.inr 7))
  have w079641 := Nat.le_self_pow two_ne_zero q
  obtain ⟨w435683, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, w787245 p, R.pair.2.1⟩, w456038, km, w076561, w484959, fun x r w => w433392 R.w051283 r.symm
    (w704880 _ (w992351 r) fun v => hθ _ ▸ (w _ (w875734 p₀ v)).symm), fun x r => w397363 p.cm.2.2.2.1 (R.w051283 x (Commute.of_map w853170 (w542506 rfl r).symm)
      fun k => Commute.of_map w853170 (w542506 (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨w047994, w656684⟩, pow_pos q0 2, by omega, w398810,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← w481604 (ρ := ρ₀), w750412]; exact w283547 dq (w640571 q (w269440 (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, w392221 w158012 ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) w656684.symm).eq, mul_assoc, w260135, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, w678877, ← w506176, w512593, w506176, w506176, mulVec_mulVec, ← w926562]; exact w283547 dq (w763863 q (w269440 (.inr 5))) k⟩⟩
    ((w269440 (.inr 8)).pow two_ne_zero) hθ
  have w166225 := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, pow_pos (pow_pos (pow_pos q0 2) c) 13, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left w087246 2) c) 13
  replace w398810 := fun x w => w097175 c0.ne' (w398810 x w)
  replace dq := fun k => w097175 c0.ne' (w097175 two_ne_zero (dq k))
  have w544493 := w097175 c0.ne' (w097175 two_ne_zero (w954871 (w209388 q (w269440 (.inr 2)))))
  have w614456 : (w825663 D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((w269440 (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, w464974⟩ := f.w221971
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam w435683).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have w897715 : ∀ b ∈ Subalgebra.centralizer ℚ (w413139 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (w258383 ρ (w343542 (φ * φ') *ᵥ v)) := fun b r =>
    w466768 _ (w992351 (w774017 b)) fun x => w178794 (w450218 r) (w875734 p₀ _) (w443216 r x)
  have nz : w258383 ρ (w343542 (φ * φ') *ᵥ w729349 (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (w427199 m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← w506176, ← w305028, w506176, ← w678877, hF, ← w423733 (w875734 p₀ _) (w450218 w464974), ← hθ, (IsUnit.of_mul_eq_one _ w047994).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ w260135).mul_right_eq_zero, map_eq_zero_iff _ w853170] at r
    exact (one_ne_zero (congrFun (fa _ (w448304 f.fx w456038 km (mul_mem (w875734 p₀ _) (w450218 w464974)) r)) k)).elim)
  have w503544 := hF ▸ w731500 p U' (hF ▸ w897715 _ w464974) nz
  have inj : Function.Injective (w258383 ρ) := (injective_iff_map_eq_zero _).2 fun v r => w731500 p (w132305 R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [w261683, one_mulVec, map_one, mul_one, w506176] using left_ne_zero_of_mul nz)
    v (by simp [w261683, r])
  have w254364 : h *ᵥ w343542 (α * ι) *ᵥ (w343542 φ₀ *ᵥ c₁ + c₀) = w343542 φ *ᵥ w039537 (β * ι') c₁ + w039537 (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, w512593]
    refine congrArg _ (inj ?_)
    rw [← (w965663 p w230821).2.2, ← show _ = A' * w258383 ρ (w343542 _ *ᵥ _) from w929975 _ (w745423 p (w779527 σ)), mul_assoc, (w965663 p w230821).2.1, mul_one]; rfl
  have w033404 : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (w258383 ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (w600159 ρ₀ x)) → Commute y (θ (w600159 ρ₀ x))) →
      Commute y (w258383 ρ (h *ᵥ w343542 (α * ι) *ᵥ v)) := fun r k => w989982 r (W := (w459012 _).toSubmodule.comap
    (w258383 ρ ∘ₗ h.mulVecLin ∘ₗ (w343542 (α * ι)).mulVecLin)) fun x w => (w678877 x ▸ k x w :)
  have hA : (fun x => w039537 φ x + w039537 (α * ι) c₀) '' W.w409063 H (w093127 l') = (w343542 (φ * φ') *ᵥ · + (w343542 φ *ᵥ w039537 (β * ι') c₁ + w039537 (α * ι) c₀)) '' H'.X := by
    rw [← σ'.w373349, Set.image_image]
    exact Set.image_congr fun x _ => by rw [w932100, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.w373349.subset)
  rw [hA]
  generalize w343542 φ *ᵥ w039537 (β * ι') c₁ + w039537 (α * ι) c₀ = c' at *
  have w121925 : ∀ b ∈ Subalgebra.centralizer ℚ (w413139 ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (w269734 ρ z (w343542 (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (w544379 p (w774017 b).symm (by
      have := w033404 (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => w178794 (w450218 r) (w875734 p₀ _) (w b rfl)
      rw [← hy₁, show w343542 φ₀ *ᵥ _ + c₀ = w343542 (φ₀ * φ₁) *ᵥ y₁ + (w343542 φ₀ *ᵥ c₁ + c₀) by
        rw [w932100, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, w305028, w254364] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (w897715 b r (w - w343542 ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ w314287 rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 w731638
  choose w hw using cg
  have eg : up ℝ (w692049.w277309 g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have w782760 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.w317477.1 (show (up ℝ (w692049.w277309 g₀))ᵀ * _ * _ = _ by simpa only [map_mul, w741913] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at w731638
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, w343542 l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (w692049.w277309 g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst w422123
  have w603763 := w603763 p (w366948 p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have w926895 := (w423733 (w450218 w164545) (w450218 w164545)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := w647317 (w450218 w164545) d0
  have w459039 := (w423733 (w450218 w464974) (w450218 w464974)).symm.trans (congrArg θ e1)
  have w367924 := w647317 (w450218 w464974) e2
  have w801853 := (w423733 (w450218 w464974) (w450218 w164545)).symm.trans (congrArg θ w221971)
  have w419881 : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, w367924] using congrArg (v201174 ψ) w801853
  have w485400 : ∀ {y}, y ∈ H'.X → Commute (w269734 ρ z (w343542 (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (w544379 p (w774017 _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have w173335 : ∀ y, Commute (w269734 ρ z y) (up ℝ a) := fun y => (w544379 p (Commute.refl _) (w220290 p y).symm).symm
  have w893730 := w121925 _ w464974 (by rw [e1, e1])
  have w983202 := w863670 sk g1 g2 E2 (w485400 hx) w731638 w801853 w419881 (w893730 x') w603763 (w893730 x) w314287 w398810 eg w782760 w435683 (by
    have l := w220432 sk w603763 w459039 w367924 (.one_right _) (w893730 x) (.one_left _)
    simp only [one_mul, sk.v122109, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := w863670 sk g1 g2 E2 (w485400 hx) w731638 (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, w926895]) (by rw [← mul_assoc, ← (w774017 _).eq, mul_assoc, w926895])
    ((w173335 _).mul_right (w485400 hx')) w603763 ((w173335 _).mul_right (w485400 hx)) w314287 w398810 eg w782760 (by
      obtain ⟨r, k, w⟩ := w833574 R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (w954871 (w 1 (le_antisymm k.2 k.1).dvd)) w544493) (by
      have l := w220432 sk w603763 w926895 E2 (w173335 _) (w485400 hx) (w774017 _)
      rw [da', neg_mul, ← map_mul, trace_neg, w137381, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have w661122 : Commute (up ℝ a) w := w772506 (mul_pos (pow_pos (by omega : 0 < Q) 13) w314287) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * w269027 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (w774017 (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have w428499 : v201174 ψ g * θ e₁ = θ e₁ * v201174 ψ g := by simpa only [sk.mul, w367924] using congrArg (v201174 ψ) w983202.eq
  have w920222 : v201174 ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * v201174 ψ g := by rw [map_add, map_sub, sk.v122109, sk.mul, w367924]
  obtain ⟨G, v, w573381, w659517, w979360, aG, G2, w792351, w172155⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) w603763 (w173335 _).symm
    (mul_pos (pow_pos (by omega) 4) w314287) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem w782760 w435683) (w661122.mul_right ((w774017 _).smul_right Q)) (by
      rw [w920222]
      linear_combination (norm := noncomm_ring) w459039 + w459039 - w983202.eq * θ e₁ - g * w459039 - θ e₁ * w428499 - w459039 * v201174 ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) w459039 - g * w459039) fun b r k => ⟨w121925 b r k x, by
      have u1 : θ e₁ * θ b = θ b := (w423733 (w450218 w464974) (w450218 r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have w780697 : θ b * θ e₁ = θ b := (w423733 (w450218 r) (w450218 w464974)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [w920222, ← w428499, ← w983202.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, w780697, mul_one, sub_self, zero_add, ← mul_assoc]
      exact w707046 sk g1 g2 E2 (w485400 hx) w731638 (by rw [← w780697, mul_assoc, w801853]) (by rw [← u1, ← mul_assoc, w419881]) (w121925 b r k x')⟩
  have w575353 := w370625 p (w132305 R.cut.1)
  simp only [w261683, mulVecLin_one, LinearMap.comp_id] at w575353
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, w439204 w430405, mul_one]
  refine (v761359 p U' inj w314287 (by omega) dq w614456 w398810 (w381899 (w846888 (w846888 w430405 (p.inv i).1) (w886663 w430405)).2.2) (by
    rw [← w932100, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, w439204 w430405, w261683]) cr (w774017 _).symm w926895 E2 w544493 w419881 w503544
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ w603763 (w893730 x) eg w782760 g1 g2 w731638 w983202 w659517 w573381 w979360 aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * w459039) (w792351 _ w464974) (w792351 _ w164545) (w254364 ▸ w033404 (S := w413139 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(w220290 p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [w926562, ← w506176]; exact (w745423 p₀ U₀ _).symm⟩)
      fun x r => (w792351 _ r).symm) (w704880 _ (w234225 aG w575353) fun x => w172155 0 _ w575353 ?_ _ ⟨x, rfl⟩)
    (w466768 _ (w234225 aG (w370625 p U')) fun x => w172155 1 _ (w370625 p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, w853170 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (w678877 x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨w343542 ι'' *ᵥ w729349 x, ((w678877 _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (w506176 _ x).symm).trans (w305028 _)))).symm⟩
  rw [map_mul, map_mul _ _ (w277309 γ), show up ℝ (w277309 γ) = w656176 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end w581521.w011635
